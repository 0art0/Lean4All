From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(* Distributed under the terms of the MIT license. *)
(** Soundness of the one-context checker (TO_REVIEW.md, section 5.3).
    The property carried through the call graph: an accepted comparison of two
    terms typed in the same context at convertible types is a conversion of the
    specification, a weak head normal form is a reduct, an inferred type is a
    type and an inferred sort is a sort. The per-request obligations are
    collected in [untyped_soundness_obligations]; [untyped_sound] derives the
    theorem from them by induction over the graph. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSimulations TemplateConversionSplitNeutrals.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts TemplateConversionSplitNeutrals.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes PCUICSafeConversionView PCUICSafeConversionElChains.
From MetaRocq.PCUIC Require PCUICLiftTower PCUICEraseAnnotations PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse PCUICConstructorObserver PCUICComputationalNormalSound.
Import TemplateConversionSimulations.TemplateConversionSpine.
Set Default Goal Selector "!".

(** The pairs of types at which the lazy delta comparison is run: [Chain]
    related types, or two sorts (TO_REVIEW note 163.9).  Each checker passes
    a relation containing them: the Template checker this one, the almost
    untyped checker its [comparable_types]. *)
Definition lazy_delta_base_types {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ A B : Type :=
  PCUICConversionChain.Chain Σ Γ A B + ∑ s s', A = tSort s × B = tSort s'.


Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
  .
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Let body := Untyped.step declarations universes.

(** Unlike [template_heterogeneous_conversion], the operands' types are
    assumed related: proof irrelevance is decided before any descent, so two
    proofs of different propositions must not be related. Two types are
    compared whatever their sorts (the domains of two convertible products
    may live in different sorts, a lift moving one of them up); a type is
    never a proof. The property carried through the recursion is the
    lift-insensitive join of the split checker (TO_REVIEW note 75): each side
    converts, at its own type, to a term with the same erasure. Once the
    types are chain related, [template_erased_join_conversion] turns the join
    into a conversion at the left type. *)
Definition comparable_types Γ A B : Type :=
 (PCUICConversionChain.Chain Σ Γ A B
  + (∑ s s', (A = tSort s) * (B = tSort s')))
 + (∑ na sA sB D C na' sA' sB' D' C' l l',
    (PCUICEraseAnnotations.up_core A = tProd na sA sB D C) * (PCUICEraseAnnotations.up_core C = tSort l) *
    (PCUICEraseAnnotations.up_core B = tProd na' sA' sB' D' C') * (PCUICEraseAnnotations.up_core C' = tSort l') *
    PCUICConversionChain.Chain Σ Γ D D').

(** What an accepted comparison guarantees, by the case of the types
    (TO_REVIEW note 163): at chain related types the lift-insensitive join;
    at two sorts a [Chain] of the two types, which goes up through the lifts
    (the ruling on note 162.7); at two arities with chain related domains,
    the eta bodies are chain related types. *)
Definition comparable_join Γ t u A B (c : comparable_types Γ A B) : Prop :=
 match c with
 | inl (inl _) => TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u
 | inl (inr _) => ∥ PCUICConversionChain.Chain Σ Γ t u ∥
 | inr (existT na (existT sA (existT sB (existT D (existT C (existT na'
     (existT sA' (existT sB' (existT D' (existT C' _)))))))))) =>
     ∥ PCUICSafeConversionElChains.arity_body (Σ := Σ) Γ na sA sB D C na' sA' sB' D' C' t u ∥
 end.

Definition untyped_convertible Γ t u : Prop :=
 forall A B, typing Σ Γ t A -> typing Σ Γ u B -> forall c : comparable_types Γ A B,
 comparable_join Γ t u A B c.

(** A typed conversion gives an erased join. Conversion between type
    codes at a sort also gives a [Chain] step, as [comparable_conv] records. *)
Lemma conversion_join {Γ t u A} : convSpec0 typing Σ Γ  t u A ->
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ t u.
Proof.
 intros c A' B' left right. apply sq. exists u, u. split; [|split].
 - exact (PCUICNormalSound.conversion_retype wfΣ c left).
 - exact (conv_Refl typing Σ Γ  u B' right).
 - reflexivity.
Qed.

Definition comparable_conv {Γ A B s} (c : convSpec0 typing Σ Γ  A B (tSort s)) :
 comparable_types Γ A B :=
 inl (inl (PCUICConversionChain.chain_cons (s; c) (PCUICConversionChain.chain_nil _ _ _))).

Definition comparison_sound Γ' t' u' (r : option bool) : Prop :=
 r = Some true -> forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
 untyped_convertible Γ t u.

(** Neutral comparisons carry the stronger property of
    [template_heterogeneous_conversion]: a rigid head fixes the type, so no
    assumption on the operands' types is needed. The arguments of an
    application are compared under [comparison_sound]; their types are
    convertible by injectivity of products once the heads are. The property
    is stated below the sort lifts, which [trans] erases: a lifted neutral and
    its unlifted core have different types. It is stated for sources with a
    plain spine (TO_REVIEW note 99): an arity lift inside a spine changes the
    type of the application, so the conversion at the left type holds only
    once the lifts are pushed to the root, which [spine_normal] does. *)
Definition neutral_convertible Γ t u : Prop :=
 match t with
 | tInd _ _ _ => untyped_convertible Γ t u
 | tConstruct i _ _ _ => untyped_convertible Γ t u ×
     (forall md id, declared_inductive Σ i md id -> ind_var i md id = None ->
      template_heterogeneous_conversion Σ Γ t u)
 | _ => template_heterogeneous_conversion Σ Γ t u
 end.

Definition neutral_sound Γ' t' u' (r : option bool) : Prop :=
 r = Some true -> forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u ->
 spine_plain t -> spine_plain u ->
 neutral_convertible Γ (strip_up t) (strip_up u).

Local Abbreviation join := (TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ).

(** A heterogeneous conversion below the lifts is a join of the lifted terms. *)
Lemma heterogeneous_join {Γ t u} :
 template_heterogeneous_conversion Σ Γ
   (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts t)
   (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts u) ->
 join Γ Γ t u.
Proof.
 intro h.
 enough (j : join Γ Γ t (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts u))
   by exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_strip_lifts_right wfΣ u j).
 induction t; cbn [TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts] in h |- *;
   try (intros A B left right; destruct (h A B left right) as [c]; exact (conversion_join c A B left right)).
 - exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_up_left wfΣ (IHt h)).
 - exact (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.join_upA_left wfΣ (IHt2 h)).
Qed.

(** A join is stable under conversion of either side at its own type. *)
Lemma join_conversion {Γ t t0 u u0} :
 (forall A, typing Σ Γ t A -> convSpec0 typing Σ Γ t t0 A) ->
 (forall B, typing Σ Γ u B -> convSpec0 typing Σ Γ u u0 B) ->
 join Γ Γ t0 u0 -> join Γ Γ t u.
Proof.
 intros ct cu j A B left right.
 pose proof (cl := ct _ left). pose proof (cr := cu _ right).
 destruct (j A B (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cl).2
   (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cr).2) as [(t1 & u1 & c1 & c2 & e)].
 apply sq. exists t1, u1. split; [|split; [|exact e]].
 - exact (conv_Trans _ _ _ _ _ _ _ (PCUICClosedTyp.typing_closed_context left) cl c1).
 - exact (conv_Trans _ _ _ _ _ _ _ (PCUICClosedTyp.typing_closed_context right) cr c2).
Qed.

(** Weak head normalisation is only asked of terms whose type's sort is not
    [SProp]: the proof check comes first. *)
Definition whnf_sound Γ' t' (r : option Ast.term) : Prop :=
 forall Γ t A s, Γ' = trans_local Γ -> t' = trans t -> typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 forall w, r = Some w -> ∥ ∑ t0, (trans t0 = w) × convSpec0 typing Σ Γ  t t0 A ∥.

Definition infer_sound Γ' t' (r : option Ast.term) : Prop :=
 forall Γ t A, Γ' = trans_local Γ -> t' = trans t -> typing Σ Γ t A ->
 forall X, r = Some X -> ∥ ∑ t0 X0, (trans t0 = trans t) × typing Σ Γ t0 X0 × (trans X0 = X) ×
   PCUICArityRaise.Raise Σ Γ X0 A ∥.

Definition sort_sound Γ' A' (r : option sort) : Prop :=
 forall Γ A s0, Γ' = trans_local Γ -> A' = trans A -> typing Σ Γ A (tSort s0) ->
 forall s, r = Some s -> ∥ ∑ A0, (trans A0 = trans A) × typing Σ Γ A0 (tSort s) ×
   leq_sort (global_ext_constraints Σ) s s0 ∥.

Local Abbreviation split := (@template_split_body declarations universes backend).

(** The local requests carry the split checker's graph: on them this checker
    runs the split checker's own steps, with the single context on both
    sides, so their verdicts are the split checker's. *)
Definition sound_request (q : untyped_request) : untyped_response q -> Prop :=
 match q return untyped_response q -> Prop with
 | untyped_conv Γ t u => comparison_sound Γ t u
 | untyped_neutral Γ t u => neutral_sound Γ t u
 | untyped_local (request_whnf Γ t) => fun r => graph split (split_local (request_whnf Γ t)) r /\ whnf_sound Γ t r
 | untyped_local (request_infer Γ t) => fun r => graph split (split_local (request_infer Γ t)) r /\ infer_sound Γ t r
 | untyped_local (request_sort Γ A) => fun r => graph split (split_local (request_sort Γ A)) r /\ sort_sound Γ A r
 | untyped_local (request_compare Γ A s t u) => fun r => graph split (split_local (request_compare Γ A s t u)) r
 | untyped_local (request_neutral Γ t u) => fun r => graph split (split_local (request_neutral Γ t u)) r
 | untyped_split q => fun r => graph split q r
 end.

Local Abbreviation under := (returns_under declarations universes sound_request).

(** An execution of an imported split tree is a derivation of the split
    graph: the children are split requests, which carry their graph. *)
Lemma split_import_graph a (tree : orec template_split_request template_split_response (template_split_response a)) r :
 under (untyped_split_import tree) r -> orec_graph split tree r.
Proof.
 revert r. induction tree as [x|P k ih|q k ih]; intros r execution; cbn [untyped_split_import] in execution.
 - apply under_ret_inv in execution. subst r. constructor.
 - depelim execution. apply (grd_graph _ _ _ _ h). exact (ih _ _ execution).
 - destruct q; try match goal with q' : template_request |- _ => destruct q' end;
     cbn [split_rec]; depelim execution;
     match goal with h : sound_request _ _ |- _ => cbn [sound_request] in h;
       (eapply rec_graph; [first [exact h|exact (proj1 h)]|exact (ih _ _ execution)]) end.
Qed.


(** The remaining per-step obligations: the local requests' soundness, read
    off the split checker's graph, and this checker's two comparison steps. *)
Record untyped_soundness_obligations := {
 obligation_whnf : forall Γ t r, graph split (split_local (request_whnf Γ t)) r -> whnf_sound Γ t r;
 obligation_infer : forall Γ t r, graph split (split_local (request_infer Γ t)) r -> infer_sound Γ t r;
 obligation_sort : forall Γ A r, graph split (split_local (request_sort Γ A)) r -> sort_sound Γ A r;
 obligation_conv : forall Γ t u r,
   under (Untyped.conv_step declarations universes Γ t u) r -> comparison_sound Γ t u r;
 obligation_neutral : forall Γ t u r,
   under (Untyped.neutral_step declarations universes Γ t u) r -> neutral_sound Γ t u r }.

Lemma untyped_step_sound (ob : untyped_soundness_obligations) q r :
 under (body q) r -> sound_request q r.
Proof.
 destruct q as [[Γ t|Γ t|Γ A|Γ A s t u|Γ t u]|q|Γ t u|Γ t u]; cbn [body Untyped.step]; intro execution.
 - assert (derivation : graph split (split_local (request_whnf Γ t)) r).
   { destruct (template_backend_execute_selected (split_local (request_whnf Γ t))).
     - unfold returns_under in execution. depelim execution. depelim execution.
       exact (@template_split_execute_graph _ _ backend _ h).
     - exact (split_import_graph (split_local (request_whnf Γ t)) _ _ execution). } split; [exact derivation|].
   exact (ob.(obligation_whnf) Γ t r derivation).
 - assert (derivation : graph split (split_local (request_infer Γ t)) r).
   { destruct (template_backend_execute_selected (split_local (request_infer Γ t))).
     - unfold returns_under in execution. depelim execution. depelim execution.
       exact (@template_split_execute_graph _ _ backend _ h).
     - exact (split_import_graph (split_local (request_infer Γ t)) _ _ execution). } split; [exact derivation|].
   exact (ob.(obligation_infer) Γ t r derivation).
 - assert (derivation : graph split (split_local (request_sort Γ A)) r).
   { destruct (template_backend_execute_selected (split_local (request_sort Γ A))).
     - unfold returns_under in execution. depelim execution. depelim execution.
       exact (@template_split_execute_graph _ _ backend _ h).
     - exact (split_import_graph (split_local (request_sort Γ A)) _ _ execution). } split; [exact derivation|].
   exact (ob.(obligation_sort) Γ A r derivation).
 - destruct (template_backend_execute_selected (split_local (request_compare Γ A s t u))).
   + unfold returns_under in execution. depelim execution. depelim execution.
     exact (@template_split_execute_graph _ _ backend _ h).
   + exact (split_import_graph (split_local (request_compare Γ A s t u)) _ _ execution).
 - destruct (template_backend_execute_selected (split_local (request_neutral Γ t u))).
   + unfold returns_under in execution. depelim execution. depelim execution.
     exact (@template_split_execute_graph _ _ backend _ h).
   + exact (split_import_graph (split_local (request_neutral Γ t u)) _ _ execution).
 - exact (split_import_graph q _ _ execution).
 - exact (ob.(obligation_conv) Γ t u r execution).
 - exact (ob.(obligation_neutral) Γ t u r execution).
Qed.

Theorem untyped_sound (ob : untyped_soundness_obligations) Γ t u :
 untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible Γ t u.
Proof.
 unfold untyped_reference_conversion, untyped_run. intros [defined computed].
 pose proof (execution := computational_pfix_graph (Untyped.step declarations universes) _ defined).
 rewrite (computed defined) in execution.
 exact (untyped_graph_ind declarations universes sound_request (untyped_step_sound ob) _ _ execution
   eq_refl Γ t u eq_refl eq_refl eq_refl).
Qed.

(** At chain related types the join is a conversion at the left type. *)
Lemma untyped_convertible_conversion
 (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ) {Γ t u A B} :
 untyped_convertible Γ t u -> typing Σ Γ t A -> typing Σ Γ u B -> PCUICConversionChain.Chain Σ Γ A B ->
 ∥ convSpec0 typing Σ Γ  t u A ∥.
Proof.
 intros h left right ch.
 exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
   wfΣ hInj hHeads hNorm hComparison (h A B left right (inl (inl ch))) left right ch).
Qed.

(** ** Producers of [untyped_convertible] (TO_REVIEW note 163) *)
Section Comparable.
Context (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity Σ).
Local Notation uc := PCUICEraseAnnotations.up_core.
Local Notation SL := TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts.

Lemma typed_sort {Γ t T} : typing Σ Γ t T -> ∑ s, typing Σ Γ T (tSort s).
Proof. exact (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ)). Qed.

(** A type is chain related to the core of its tower of lifts. *)
Lemma chain_up_core {Γ T s} : typing Σ Γ T (tSort s) -> PCUICConversionChain.Chain Σ Γ (uc T) T.
Proof.
 induction T in s |- *; intro h; try exact (PCUICConversionChain.chain_nil _ _ _).
 cbn [PCUICEraseAnnotations.up_core]. destruct (PCUICConversionBoundary.inversion_tUp h) as [hA [w l]].
 exact (PCUICConversionChain.chain_trans (IHT _ hA)
   (PCUICConversionChain.chain_raise hA w l (PCUICConversionChain.chain_nil _ _ _))).
Qed.

Lemma arity_chain_sort_absurd {Γ T S s na sA sB D C} : typing Σ Γ T (tSort S) ->
 uc T = tProd na sA sB D C -> PCUICConversionChain.Chain Σ Γ T (tSort s) -> False.
Proof.
 intros hT e ch. destruct (PCUICLiftTower.up_core_typed hT) as [s0 h0].
 pose proof (c := PCUICConversionChain.chain_trans (chain_up_core hT) ch).
 rewrite e in h0, c. exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ hNorm hInj h0 c).
Qed.

(** An inductive node is never chain related to a type whose core is a product. *)
Lemma ind_chain_arity_absurd {Γ i u args T S s na sA sB D C} : typing Σ Γ (tInd i u args) (tSort S) ->
 typing Σ Γ T (tSort s) -> uc T = tProd na sA sB D C ->
 PCUICConversionChain.Chain Σ Γ (tInd i u args) T -> False.
Proof.
 intros hI hT e ch.
 pose proof (c := PCUICConversionChain.chain_trans ch (PCUICConversionChain.chain_sym (chain_up_core hT))).
 rewrite e in c.
 pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hI
   ltac:(apply TypingCertificates.dn_whnf_ind) ltac:(apply TypingCertificates.dn_whnf_prod) c).
 depelim la; cbn in *; discriminate.
Qed.

(** Two chain related terms typed at sorts are [untyped_convertible]: at
    chain related types they are convertible, at two sorts the [Chain] is the
    property itself, and they are never typed at arities. *)
Lemma type_chain_convertible {Γ t u s s'} : PCUICConversionChain.Chain Σ Γ t u ->
 typing Σ Γ t (tSort s) -> typing Σ Γ u (tSort s') -> untyped_convertible Γ t u.
Proof.
 intros ch ht hu A B left right c.
 destruct c as [[chAB|(sx & sy & eA & eB)]|(na & sA & sB & D & C & na' & sA' & sB' & D' & C' & l & l' & ((((eA & eC) & eB) & eC') & dom))];
   cbn [comparable_join].
 - pose proof (uA := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym chAB) right).
   pose proof (uS := PCUICChainCollapse.chain_retype wfΣ
     (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left ht) uA).
   pose proof (cv := PCUICNormalComparisonInduction.chain_conversion_at_sort wfΣ hNorm hInj hComparison
     ch ht uS (PCUICNormalForms.normal_sort_eqb_refl _ _)).
   exact (conversion_join (PCUICNormalSound.conversion_retype wfΣ cv left)).
 - exact (sq ch).
 - exfalso. destruct (typed_sort left) as [S hS].
   exact (arity_chain_sort_absurd hS eA (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left ht)).
Qed.

(** A join at all typings is [untyped_convertible]: at two sorts the types
    with equal erasures are chain related, at two arities the eta bodies of
    the joined representatives are. *)
Lemma convertible_of_joins {Γ t u} : join Γ Γ t u -> untyped_convertible Γ t u.
Proof.
 intros j A B left right c.
 destruct c as [[chAB|(sx & sy & eA & eB)]|(na & sA & sB & D & C & na' & sA' & sB' & D' & C' & l & l' & ((((eA & eC) & eB) & eC') & dom))];
   cbn [comparable_join].
 - exact j.
 - subst A B. exact (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_join_type_chain
     wfΣ hInj hHeads hNorm hComparison j left right).
 - destruct (typed_sort left) as [SA hSA]. destruct (typed_sort right) as [SB hSB].
   pose proof (tL := PCUICLiftTower.tower_lower hSA left). pose proof (tR := PCUICLiftTower.tower_lower hSB right).
   destruct (PCUICLiftTower.up_core_typed hSA) as [U hU]. destruct (PCUICLiftTower.up_core_typed hSB) as [U' hU'].
   rewrite eA in tL, hU. rewrite eB in tR, hU'.
   destruct (j _ _ tL tR) as [(t' & u' & cL & cR & erased)].
   destruct (PCUICSafeConversionView.tower_arity_bridge (sq wfΣ) (sq hInj) (sq hNorm) (T := tProd na sA sB D C)
     (sq hU) (sq tL) eq_refl eC (sq (hU, conv_Refl typing Σ Γ _ _ hU)) eC (sq cL)) as [cl].
   destruct (PCUICSafeConversionView.tower_arity_bridge (sq wfΣ) (sq hInj) (sq hNorm) (T := tProd na' sA' sB' D' C')
     (sq hU') (sq tR) eq_refl eC' (sq (hU', conv_Refl typing Σ Γ _ _ hU')) eC' (sq cR)) as [cr].
   pose proof (tl := PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cl).
   pose proof (tr := PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cr).
   destruct tl as [tl1 tl2], tr as [tr1 tr2].
   pose proof (m := PCUICSafeConversionElChains.ctx_moves_vass_chain wfΣ
     (PCUICSafeConversionElChains.ctx_moves_refl (typing_wf_local left))
     (typing_wf_local tl1) (typing_wf_local tr1) dom).
   pose proof (crm := PCUICSafeConversionElChains.ctx_moves_conv wfΣ m cr).
   apply sq. unfold PCUICSafeConversionElChains.arity_body.
   refine (PCUICSafeConversionElChains.chain_step_left cl (PCUICSafeConversionElChains.chain_step_right crm
     (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_type_chain
       wfΣ hInj hHeads hNorm hComparison _ tl2 (PCUICSafeConversionElChains.ctx_moves_typing wfΣ m tr2)))).
   cbn. now rewrite !PCUICEraseAnnotations.erase_lift, erased.
Qed.

(** An inductive node under lifts has a type chain related to a sort. *)
Lemma ind_under_lifts_sorted {Γ t T i v args} : typing Σ Γ t T -> SL t = tInd i v args ->
 ∑ s, PCUICConversionChain.Chain Σ Γ T (tSort s).
Proof.
 induction t in T |- *; intros h e; cbn [TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts] in e;
   try discriminate.
 all: lazymatch goal with
 | h : typing _ _ (tInd ?i0 ?v0 ?a0) _ |- _ =>
   destruct (PCUICAlphaAdmissible.inversion_tInd h) as (md & id & wfl & d & ci & ok);
   exact (_; PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ h (type_Ind Σ Γ i0 v0 a0 md id wfl d ci ok))
 | h : typing _ _ (tUp _ _ _) _ |- _ =>
   destruct (PCUICConversionBoundary.inversion_tUp h) as [hX [w l]];
   exact (_; PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ h (type_Up _ _ _ _ _ hX w l))
 | h : typing _ _ (tUpA _ _ _) _ |- _ =>
   exfalso; destruct (PCUICAlphaAdmissible.inversion_tUpA h)
     as (na & sA & sB & A0 & B0 & s & sT & sU & eT & hf & hT & ec & w & l & hup);
   subst; destruct (IHt2 _ hf e) as [s0 ch];
   exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ hNorm hInj hT ch)
 end.
Qed.

(** A term whose type is chain related to a sort is chain related to its
    core below the lifts, which is typed at a sort. *)
Lemma lifts_at_sort {Γ t T s} : typing Σ Γ t T -> PCUICConversionChain.Chain Σ Γ T (tSort s) ->
 PCUICConversionChain.Chain Σ Γ (SL t) t × ∑ s0, typing Σ Γ (SL t) (tSort s0).
Proof.
 induction t in T, s |- *; intros h ch; cbn [TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.strip_lifts].
 all: try solve [exact (PCUICConversionChain.chain_nil _ _ _, (s; PCUICChainCollapse.chain_retype wfΣ ch h))].
 all: lazymatch goal with
 | h : typing _ _ (tUp _ _ _) _ |- _ =>
   destruct (PCUICConversionBoundary.inversion_tUp h) as [hX [w l]];
   destruct (IHt _ _ hX (PCUICConversionChain.chain_nil _ _ _)) as [c1 ty];
   exact (PCUICConversionChain.chain_trans c1 (PCUICConversionChain.chain_raise hX w l (PCUICConversionChain.chain_nil _ _ _)), ty)
 | h : typing _ _ (tUpA _ _ _) _ |- _ =>
   exfalso; destruct (PCUICAlphaAdmissible.inversion_tUpA h)
     as (na & sA & sB & A0 & B0 & s0 & sT & sU & eT & hf & hT & ec & w & l & hup);
   subst;
   pose proof (hU := type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf hT ec (typing_tUpA_relevant h) w l hup);
   pose proof (c := PCUICConversionChain.chain_trans
     (PCUICConversionChain.chain_sym (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ h hU)) ch);
   cbn [arity_up] in c, hup;
   exact (PCUICChainCollapse.chain_prod_sort_absurd wfΣ hNorm hInj hup c)
 end.
Qed.

Lemma neutral_cases {Γ x y} : neutral_convertible Γ x y ->
 template_heterogeneous_conversion Σ Γ x y \/ (exists i v args, x = tInd i v args /\ untyped_convertible Γ x y)
 \/ (exists i k v args, x = tConstruct i k v args /\ untyped_convertible Γ x y).
Proof.
 destruct x; cbn [neutral_convertible]; intro h; try (left; exact h); right; [left|right].
 - eauto 6.
 - destruct h as [h _]. eauto 6.
Qed.

(** A constructor node is typed at a type chain related to an inductive type. *)
Lemma construct_family {Γ i k v args T} : typing Σ Γ (tConstruct i k v args) T ->
 ∑ a S, PCUICConversionChain.Chain Σ Γ T (tInd i v a) × typing Σ Γ (tInd i v a) (tSort S).
Proof.
 intro h. destruct (PCUICAlphaAdmissible.inversion_tConstruct (wfΣ := wfΣ) h) as (md & id & cd & wfl & d & ci & ok).
 destruct (PCUICConstructorObserver.constructor_at_parameterized_family (wfΣ := wfΣ) d h) as [_ [_ fam]].
 destruct (typed_sort fam) as [S hS].
 exact (_; S; (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ _ _ _ h fam, hS)).
Qed.

(** No lift sits above a term typed at an inductive type. *)
Lemma lifts_at_ind {Γ t T i v a} : typing Σ Γ t T -> PCUICConversionChain.Chain Σ Γ T (tInd i v a) -> SL t = t.
Proof.
 intros h ch. destruct t; try reflexivity; exfalso;
   destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal h) as [H0 [hh [hH ch0]]]; depelim hh.
 - destruct (PCUICConversionBoundary.inversion_tUp hH) as [_ [w _]].
   exact (TemplateConversionSimulation.chain_sort_inductive_absurd wfΣ hInj hNorm (typing_wf_local h) w
     (PCUICConversionChain.chain_trans ch0 ch)).
 - destruct (PCUICAlphaAdmissible.inversion_tUpA hH)
     as (na & sA & sB & A0 & B0 & s & sT & sU & eT & hf & hT & ec & w & l & hup).
   subst. cbn [arity_up] in hH, ch0, hup.
   exact (PCUICChainCollapse.chain_prod_ind_absurd wfΣ hNorm hInj hup (PCUICConversionChain.chain_trans ch0 ch)).
Qed.

(** A constructor node is never below a lift. *)
Lemma construct_under_lifts {Γ t T i k v args} : typing Σ Γ t T -> SL t = tConstruct i k v args ->
 t = tConstruct i k v args.
Proof.
 induction t in T |- *; intros h e; cbn [SL] in e; try exact e.
 - destruct (PCUICConversionBoundary.inversion_tUp h) as [hX _].
   pose proof (IHt _ hX e) as ->. exfalso.
   destruct (construct_family hX) as (a0 & S & ch & hI).
   exact (TemplateConversionSimulation.chain_sort_inductive_absurd wfΣ hInj hNorm (typing_wf_local hX)
     (PCUICWfUniverses.typing_wf_sort wfΣ hX) ch).
 - destruct (PCUICAlphaAdmissible.inversion_tUpA h)
     as (na & sA & sB & A0 & B0 & s & sT & sU & eT & hf & hT & ec & w & l & hup).
   subst. pose proof (IHt2 _ hf e) as ->. exfalso.
   destruct (construct_family hf) as (a0 & S & ch & hI).
   exact (PCUICChainCollapse.chain_prod_ind_absurd wfΣ hNorm hInj hT ch).
Qed.

(** The types of a constructor node and of any other term are comparable
    only by a chain. *)
Lemma construct_comparable {Γ i k v args A B} : typing Σ Γ (tConstruct i k v args) A ->
 forall c : comparable_types Γ A B, ∑ ch, c = inl (inl ch).
Proof.
 intros left c. destruct (construct_family left) as (a & S & chI & hI).
 destruct c as [[chAB|(sx & sy & eA & eB)]|(na & sA & sB & D & C & na' & sA' & sB' & D' & C' & l & l' & ((((eA & eC) & eB) & eC') & dom))].
 - exact (chAB; eq_refl).
 - exfalso. subst A.
   exact (TemplateConversionSimulation.chain_sort_inductive_absurd wfΣ hInj hNorm (typing_wf_local left)
     (PCUICWfUniverses.typing_wf_sort wfΣ left) chI).
 - exfalso. destruct (typed_sort left) as [S0 hS0].
   exact (ind_chain_arity_absurd hI hS0 eA (PCUICConversionChain.chain_sym chI)).
Qed.

(** An accepted neutral comparison is [untyped_convertible] for any two
    sources: both are normalised to plain spines first. Below the lifts, two
    inductive nodes are chain related, other neutrals convertible. *)
Lemma neutral_convertible_sound {Γ' t' u' r} : neutral_sound Γ' t' u' r -> r = Some true ->
 forall Γ t u, Γ' = trans_local Γ -> t' = trans t -> u' = trans u -> untyped_convertible Γ t u.
Proof.
 intros ns er Γ t u eΓ et eu A B left right c.
 destruct (spine_normal wfΣ hNorm hInj t _ _ left) as (t0 & et0 & ct & pt).
 destruct (spine_normal wfΣ hNorm hInj u _ _ right) as (u0 & eu0 & cu & pu).
 pose proof (h := ns er Γ _ _ eΓ
   (eq_trans et (eq_sym (eq_trans (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.trans_strip_lifts t0) et0)))
   (eq_trans eu (eq_sym (eq_trans (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.trans_strip_lifts u0) eu0)))).
 unfold spine_plain in h. rewrite !strip_up_strip_lifts in h. specialize (h pt pu).
 destruct (neutral_cases h) as [hh|[(i & v & args & e & hc)|(i & k & v & args & e & hc)]].
 - refine (convertible_of_joins _ A B left right c).
   refine (join_conversion (t0 := t0) (u0 := u0) _ _ _).
   + intros X hX. exact (PCUICNormalSound.conversion_retype wfΣ ct hX).
   + intros X hX. exact (PCUICNormalSound.conversion_retype wfΣ cu hX).
   + apply heterogeneous_join. exact hh.
 - pose proof (t0A := snd (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ ct)).
   pose proof (u0B := snd (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cu)).
   destruct (ind_under_lifts_sorted t0A e) as [sA chA].
   assert (chB : ∑ sB, PCUICConversionChain.Chain Σ Γ B (tSort sB)).
   { destruct c as [[chAB|(sx & sy & eA & eB)]|(na & sA0 & sB0 & D & C & na' & sA' & sB' & D' & C' & l & l' & ((((eA & eC) & eB) & eC') & dom))].
     - exact (sA; PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym chAB) chA).
     - subst B. exact (sy; PCUICConversionChain.chain_nil _ _ _).
     - exfalso. destruct (typed_sort left) as [S hS]. exact (arity_chain_sort_absurd hS eA chA). }
   destruct chB as [sB chB].
   destruct (lifts_at_sort t0A chA) as [c0 [s0 h0]].
   destruct (lifts_at_sort u0B chB) as [c1 [s1 h1]].
   destruct (hc _ _ h0 h1 (inl (inr (s0; s1; (eq_refl, eq_refl))))) as [inner].
   pose proof (tS := PCUICChainCollapse.chain_retype wfΣ chA left).
   pose proof (uS := PCUICChainCollapse.chain_retype wfΣ chB right).
   pose proof (ctS := PCUICNormalSound.conversion_retype wfΣ ct tS).
   pose proof (cuS := PCUICNormalSound.conversion_retype wfΣ cu uS).
   refine (type_chain_convertible _ tS uS A B left right c).
   exact (PCUICSafeConversionElChains.chain_step_left ctS (PCUICSafeConversionElChains.chain_step_right cuS
     (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym c0) (PCUICConversionChain.chain_trans inner c1)))).
 - pose proof (t0A := snd (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ ct)).
   pose proof (u0B := snd (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cu)).
   pose proof (ex := construct_under_lifts t0A e).
   pose proof (t0A' := t0A). rewrite ex in t0A'.
   destruct (construct_comparable t0A' c) as [chAB ->].
   destruct (construct_family t0A') as (a & S & chI & hI).
   pose proof (ey := lifts_at_ind u0B (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym chAB) chI)).
   rewrite ey in hc; try rewrite e in hc; rewrite <- ex in hc.
   refine (convertible_of_joins _ A B left right (inl (inl chAB))).
   refine (join_conversion (t0 := t0) (u0 := u0) _ _ _).
   + intros X hX. exact (PCUICNormalSound.conversion_retype wfΣ ct hX).
   + intros X hX. exact (PCUICNormalSound.conversion_retype wfΣ cu hX).
   + intros A' B' l' r'.
     pose proof (j := hc A' B' l' r'
       (inl (inl (PCUICConversionChain.chain_trans (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ _ _ _ l' t0A)
         (PCUICConversionChain.chain_trans chAB (PCUICAnnotatedTypingUnique.typing_unique wfΣ Γ _ _ _ u0B r')))))).
     cbn [comparable_join] in j. exact (j A' B' l' r').
Qed.

(** ** Discharged pieces *)

(** The syntactic shortcut is sound without any typing assumption on the pair. *)
Lemma shortcut_sound Γ' t' u' :
 template_partial_shortcut t' u' = true -> comparison_sound Γ' t' u' (Some true).
Proof.
 intros accepted _ Γ t u -> -> ->.
 exact (convertible_of_joins (TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
   wfΣ hInj hNorm t u Γ Γ accepted)).
Qed.
End Comparable.
End Soundness.
