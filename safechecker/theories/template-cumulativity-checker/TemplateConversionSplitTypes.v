From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Lemma template_native_disjoint_inductive ind inst args right :
 template_native_disjoint (Ast.mkApps (Ast.tInd ind inst) args) right = false.
Proof. destruct args; reflexivity. Qed.

Lemma template_native_disjoint_inductive_right left ind inst args :
 template_native_disjoint left (Ast.mkApps (Ast.tInd ind inst) args) = false.
Proof. destruct args; destruct left; reflexivity. Qed.

(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionBackend.
(* Distributed under the terms of the MIT license. *)
(** The two-context checker: blocks, constructors, types and records.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTwoContextsBlockAgreement] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCases PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICErasureSimulation PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism PCUICNormalSound.
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation TemplateConversionVerdicts TemplateConversionSimulations.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionOrigins TemplateConversionPrincipalReaders TemplateConversionPartialProofs TemplateConversionAgreements TemplateConversionFoundations PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionSplitNeutrals.
From MetaRocq.SafeChecker Require TemplateConversionSplitMovable.
From MetaRocq.Utils Require PartialFixpoint.
From Partial Require Partial PFix.
From Equations Require Equations.
From Stdlib Require ssreflect Lia.

(** A typing at a sort that is not SProp makes the typed type relevant. *)
Ltac nonproof_relevant h e :=
  eexists; split; [exact h|constructor; clear -e;
    lazymatch type of e with Universes.Sort.is_sprop ?s = false => destruct s; first [reflexivity|discriminate e] end].
Module TemplateConversionTwoContextsBlockAgreement.
Arguments existT {A P}.
(** Recursive declarations are compared at their independently established
    sorts, before the two recursive body contexts are related. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCases PCUICAnnotatedCumulTyping.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPrincipalReaders.TemplateConversionContextualJoint TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionAgreements.TemplateConversionPositive TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsBlocks TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionFoundations.TemplateConversionTranslation PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module B := TemplateBasicAst.

Section Types.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_retained_type_agreement Γ Δ A B s r n m
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Δ B m r)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (smaller : csize left + csize right < comparison_forest_size evidence.1)
 (earlier : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child) :
 exists answer, graph body
   (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0) (trans A) (trans B)) (Some answer) /\
   (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ A B ∥).
Proof.
 pose (child := template_contextual_types wfΣ Γ Δ A B s r
   (sq (C.deep_type_has_type Σ _ _ _ _ left))
   (sq (C.deep_type_has_type Σ _ _ _ _ right)) contexts).
 pose (forest := [pack_comparison_certificate left; pack_comparison_certificate right]).
 assert (selected : template_partial_represents (partial_comparison (simulation_types child)) (forest, 0)).
 { exact (template_contextual_types_represents wfΣ _ _ _ _ _ _ _ _ left right contexts). }
 assert (lower : template_partial_evidence_lt (forest, 0) evidence).
 { left. change (csize left + (csize right + 0) < comparison_forest_size evidence.1). lia. }
 exact (earlier child (forest, 0) selected lower).
Qed.
End Types.

Section Lists.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Lemma template_split_mfix_list_agreement Γ Ξ Δ Ω
 (evidence : template_partial_evidence (Σ := Σ))
 (check : B.def Ast.term -> B.def Ast.term -> TemplateSplit.action bool)
 (relation : BasicAst.def sort term -> BasicAst.def sort term -> Prop)
 (entry : forall d e nT nTl nx nU nUl ny
   (typeL : C.deep_type Σ Γ d.(dtype) nT d.(dsort))
   (valueL : C.deep_normal Σ (Γ ,,, Ξ) d.(dbody) nx (lift0 #|Ξ| d.(dtype)) nTl d.(dsort))
   (typeR : C.deep_type Σ Δ e.(dtype) nU e.(dsort))
   (valueR : C.deep_normal Σ (Δ ,,, Ω) e.(dbody) ny (lift0 #|Ω| e.(dtype)) nUl e.(dsort)),
   on_def_type (lift_typing1 (typing Σ)) Γ d ->
   on_def_type (lift_typing1 (typing Σ)) Δ e ->
   csize typeL + csize valueL + csize typeR + csize valueR < comparison_forest_size evidence.1 ->
   exists answer, exec (check (template_erased_definition d) (template_erased_definition e)) (Some answer) /\
     (answer = true <-> relation d e)) :
 forall ds n (left : C.deep_mfix Σ Γ Ξ ds n) es m (right : C.deep_mfix Σ Δ Ω es m),
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_type (lift_typing1 (typing Σ)) Δ) es ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.compare_list check
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
   (answer = true <-> ∥ All2 relation ds es ∥).
Proof.
 intro ds. induction ds as [|d ds ih]; intros n left es m right typedL typedR bounded;
   destruct es as [|e es].
 - exists true. split; [constructor|]. split; [intros; apply sq; constructor|reflexivity].
 - exists false. split; [constructor|]. split; [discriminate|intros [pairs]; depelim pairs].
 - exists false. split; [constructor|]. split; [discriminate|intros [pairs]; depelim pairs].
 - depelim left. depelim right. depelim typedL. depelim typedR.
   assert (entry_lower : csize left1 + csize left2 + csize right1 + csize right2 < comparison_forest_size evidence.1).
   { change (S (csize left1 + csize left2 + csize left3) +
       S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct (entry _ _ _ _ _ _ _ _ left1 left2 right1 right2 o o0 entry_lower)
     as [answer [first correct]].
   cbn [map TemplateSplit.compare_list]. destruct answer.
   + assert (tail_bound : csize left3 + csize right3 <= comparison_forest_size evidence.1).
     { change (S (csize left1 + csize left2 + csize left3) +
         S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
     destruct (ih _ left3 _ _ right3 typedL typedR tail_bound) as [last [rest rest_correct]].
     exists last. split; [apply template_backend_and_true; assumption|]. split.
     * intro accepted. destruct (proj1 rest_correct accepted) as [tail].
       apply sq. constructor; [exact (proj1 correct eq_refl)|exact tail].
     * intros [pairs]. depelim pairs. apply (proj2 rest_correct). now apply sq.
   + exists false. split; [apply template_backend_and_false; exact first|]. split; [discriminate|].
     intros [pairs]. depelim pairs. exact (proj2 correct r).
Qed.
End Lists.

Section TypePass.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_split_definition_type_relation Γ (d e : BasicAst.def sort term) : Prop :=
 d.(rarg) = e.(rarg) /\ eq_binder_annot d.(dname) e.(dname) /\
 ∥ PCUICConversionChain.Chain Σ Γ d.(dtype) e.(dtype) ∥.

Theorem template_split_recursive_types_agreement Γ Ξ Δ Ω ds es n m
 (left : C.deep_mfix Σ Γ Ξ ds n) (right : C.deep_mfix Σ Δ Ω es m)
 (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
 (typedR : All (on_def_type (lift_typing1 (typing Σ)) Δ) es)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ))
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child) :
 exists answer, orec_returns body (TemplateSplit.compare_list
   (fun d e => if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)
     then TemplateSplit.types (trans_local Γ) (trans_local Δ) d.(B.dtype) e.(B.dtype)
     else TemplateSplit.pure (Some false))
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
 (answer = true <-> ∥ All2 (template_split_definition_type_relation Γ) ds es ∥).
Proof.
 unshelve eapply (template_split_mfix_list_agreement declarations (template_universes Σ)
   Γ Ξ Δ Ω evidence _ (template_split_definition_type_relation Γ) _
   ds n left es m right typedL typedR bounded).
 intros d e nT nTl nx nU nUl ny typeL valueL typeR valueR declL declR smaller.
 cbn [template_erased_definition B.rarg B.dname B.dtype].
 destruct (Nat.eqb d.(rarg) e.(rarg) &&
   eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)) eqn:metadata.
 - apply andb_true_iff in metadata as [indices names].
   apply Nat.eqb_eq in indices. apply ReflectEq.eqb_eq in names.
   destruct (template_split_retained_type_agreement wfΣ hInj hHeads hNorm hComparison declarations evidence
     Γ Δ _ _ _ _ _ _ typeL typeR contexts ltac:(lia) earlier) as [answer [computed correct]].
   exists answer. split; [apply template_backend_compare; exact computed|].
   unfold template_split_definition_type_relation. split.
   + intro yes. exact (conj indices (conj names (proj1 correct yes))).
   + intros [_ [_ converted]]. exact (proj2 correct converted).
 - exists false. split; [constructor|]. split; [discriminate|].
   intros [indices [names converted]]. change (d.(dname).(binder_relevance) = e.(dname).(binder_relevance)) in names.
   rw indices names Nat.eqb_refl ReflectEq.eqb_refl in metadata. discriminate.
Qed.

Lemma template_split_definition_chains Γ ds es
 (paired : ∥ All2 (template_split_definition_type_relation Γ) ds es ∥) :
 ∥ All2 (fun d e => PCUICConversionChain.Chain Σ Γ d.(dtype) e.(dtype)) ds es ∥.
Proof.
 destruct paired as [paired]. apply All2_sq.
 eapply All2_impl; [exact paired|]. intros d e [_ [_ chain]]. exact chain.
Qed.
End TypePass.

Section BodyPass.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations)
 (evidence : template_partial_evidence (Σ := Σ))
 (Γ Δ : context) (block block' : mfixpoint)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, fix_context block) (Δ ,,, fix_context block') ∥)
 (local : ∥ wf_local Σ (Γ ,,, fix_context block) ∥)
 (lengths : #|fix_context block'| = #|fix_context block|).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Variable earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

(** The bodies of two blocks whose types are chain related (note 37): the
    relation [chain_mfixpoint] read against a fixed block context. *)
Definition template_split_chain_bodies Ξ mfix (ds es : mfixpoint) : Type :=
  All2 (fun d d' =>
    PCUICConversionChain.Chain Σ Ξ d.(dtype) d'.(dtype) ×
    convSpec0 typing Σ (Ξ ,,, fix_context mfix)  d.(dbody) d'.(dbody)
      (lift0 #|fix_context mfix| d.(dtype)) ×
    Box (d.(rarg) = d'.(rarg)) ×
    Box (eq_binder_annot d.(dname) d'.(dname)) ×
    Box (relevance_of_sort d.(dsort) = relevance_of_sort d'.(dsort))) ds es.

Definition template_split_definition_body_check (d e : B.def Ast.term) : TemplateSplit.action bool :=
 TemplateSplit.compare
   (template_fix_context (map template_erased_definition block) ++ trans_local Γ)
   (TemplateSyntaxSharing.shared_lift #|block| 0 d.(B.dtype)) (template_relevance_sort d.(B.dname).(binder_relevance))
   (template_fix_context (map template_erased_definition block') ++ trans_local Δ)
   (TemplateSyntaxSharing.shared_lift #|block'| 0 e.(B.dtype)) (template_relevance_sort e.(B.dname).(binder_relevance))
   d.(B.dbody) e.(B.dbody).

Lemma template_split_recursive_body_entry d e nT nTl nx nU nUl ny
 (typeL : C.deep_type Σ Γ d.(dtype) nT d.(dsort))
 (valueL : C.deep_normal Σ (Γ ,,, fix_context block) d.(dbody) nx
   (lift0 #|fix_context block| d.(dtype)) nTl d.(dsort))
 (typeR : C.deep_type Σ Δ e.(dtype) nU e.(dsort))
 (valueR : C.deep_normal Σ (Δ ,,, fix_context block') e.(dbody) ny
   (lift0 #|fix_context block'| e.(dtype)) nUl e.(dsort))
 (declL : on_def_type (lift_typing1 (typing Σ)) Γ d)
 (declR : on_def_type (lift_typing1 (typing Σ)) Δ e)
 (commonType : on_def_type (lift_typing1 (typing Σ)) Γ e)
 (commonBody : on_def_body (lift_typing1 (typing Σ)) (fix_context block') Γ e)
 (types : template_split_definition_type_relation (Σ := Σ) Γ d e)
 (smaller : csize valueL + csize valueR < comparison_forest_size evidence.1) :
 exists answer, exec (template_split_definition_body_check
   (template_erased_definition d) (template_erased_definition e)) (Some answer) /\
 (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ d.(dtype) e.(dtype) ×
   convSpec0 typing Σ (Γ ,,, fix_context block)  d.(dbody) e.(dbody)
     (lift0 #|fix_context block| d.(dtype)) ×
   Box (d.(rarg) = e.(rarg)) × Box (eq_binder_annot d.(dname) e.(dname)) ×
   Box (relevance_of_sort d.(dsort) = relevance_of_sort e.(dsort)) ∥).
Proof.
 destruct types as [index [names [types]]].
 pose (left_type := C.deep_type_has_type Σ _ _ _ _ typeL).
 pose (left_body := C.deep_normal_soundness Σ _ _ _ _ _ _ valueL).
 pose (right_body := C.deep_normal_soundness Σ _ _ _ _ _ _ valueR).
 destruct (def_type_typing (sq commonType)) as [right_type].
 pose proof (sorts := PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj types left_type right_type).
 assert (moved : ∥ typing Σ (Γ ,,, fix_context block) e.(dbody)
   (lift0 #|fix_context block| d.(dtype)) ∥).
 { destruct contexts as [moves], local as [local'].
   pose proof (here := EC.ctx_moves_typing wfΣ moves right_body). rw lengths in here.
   pose proof (lifted := PCUICNormalSound.chain_weakening_0 wfΣ (Γ' := fix_context block) local'
     (PCUICConversionChain.chain_sym types)).
   exact (sq (PCUICChainCollapse.chain_retype wfΣ lifted here)). }
 destruct (template_split_retained_argument_agreement declarations evidence earlier
   _ _ _ _ _ _ _ _ _ _ _ _ valueL valueR contexts moved sorts smaller)
   as [answer [computed correct]].
 exists answer. split.
 - unfold template_split_definition_body_check.
   apply template_backend_compare.
   cbn [template_erased_definition B.dname B.dtype B.dbody].
   unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.syntax_equal.
   rw -!fix_context_length -!trans_lift.
   assert (contextL : trans_local (Γ ,,, fix_context block) =
     template_fix_context (map template_erased_definition block) ++ trans_local Γ).
   { unfold trans_local at 1. rw map_app. now rw -trans_fix_context. }
   assert (contextR : trans_local (Δ ,,, fix_context block') =
     template_fix_context (map template_erased_definition block') ++ trans_local Δ).
   { unfold trans_local at 1. rw map_app. now rw -trans_fix_context. }
   rw -contextL -contextR. eapply template_split_compare_relevance;
     [symmetry; exact (template_binder_relevance_sort declL)
     |symmetry; exact (template_binder_relevance_sort declR)|exact computed].
 - split.
   + intro accepted. destruct (proj1 correct accepted) as [bodies].
     exact (sq (types, (bodies, (box index, (box names, box sorts))))).
   + intros [entry]. apply (proj2 correct). exact (sq entry.2.1).
Qed.

Theorem template_split_recursive_bodies_agreement :
 forall ds n (left : C.deep_mfix Σ Γ (fix_context block) ds n)
   es m (right : C.deep_mfix Σ Δ (fix_context block') es m),
 All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
 All (on_def_type (lift_typing1 (typing Σ)) Δ) es ->
 All (on_def_type (lift_typing1 (typing Σ)) Γ) es ->
 All (on_def_body (lift_typing1 (typing Σ)) (fix_context block') Γ) es ->
 ∥ All2 (template_split_definition_type_relation (Σ := Σ) Γ) ds es ∥ ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.compare_list template_split_definition_body_check
   (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
 (answer = true <-> ∥ template_split_chain_bodies Γ block ds es ∥).
Proof.
 intro ds. induction ds as [|d ds ih]; intros n left es m right typedL typedR commonTypes commonBodies [types] bounded;
   depelim types.
 - exists true. split; [constructor|]. split; [intro; apply sq; constructor|reflexivity].
 - depelim left. depelim right. depelim typedL. depelim typedR. depelim commonTypes. depelim commonBodies.
   assert (smaller : csize left2 + csize right2 < comparison_forest_size evidence.1).
   { change (S (csize left1 + csize left2 + csize left3) +
       S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct (template_split_recursive_body_entry _ _ _ _ _ _ _ _
     left1 left2 right1 right2 o o0 o1 o2 t smaller) as [answer [first correct]].
   cbn [map TemplateSplit.compare_list]. destruct answer.
   + assert (tail_bound : csize left3 + csize right3 <= comparison_forest_size evidence.1).
     { change (S (csize left1 + csize left2 + csize left3) +
         S (csize right1 + csize right2 + csize right3) <= comparison_forest_size evidence.1) in bounded. lia. }
     destruct (ih _ left3 _ _ right3 typedL typedR commonTypes commonBodies (sq types) tail_bound)
       as [last [rest rest_correct]].
     exists last. split; [apply template_backend_and_true; assumption|]. split.
     * intro accepted. destruct (proj1 rest_correct accepted) as [tail].
       destruct (proj1 correct eq_refl) as [head]. apply sq. now constructor.
     * intros [pairs]. depelim pairs. apply (proj2 rest_correct). now apply sq.
   + exists false. split; [apply template_backend_and_false; exact first|]. split; [discriminate|].
     intros [pairs]. depelim pairs. apply (proj2 correct). now apply sq.
Qed.
End BodyPass.

Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Theorem template_split_recursive_block_agreement Γ Δ ds es n m
 (left : C.deep_mfix Σ Γ (fix_context ds) ds n)
 (right : C.deep_mfix Σ Δ (fix_context es) es m)
 (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
 (typedR : All (on_def_type (lift_typing1 (typing Σ)) Δ) es)
 (commonTypes : All (on_def_type (lift_typing1 (typing Σ)) Γ) es)
 (commonBodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es)
 (localL : wf_local Σ (Γ ,,, fix_context ds))
 (localR : wf_local Σ (Γ ,,, fix_context es))
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ))
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 exists answer, orec_returns body
   (TemplateSplit.recursive_block (trans_local Γ) (trans_local Δ)
     (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
 (answer = true <-> ∥ PCUICNormalInjectivity.chain_mfixpoint Σ Γ ds es ∥).
Proof.
 destruct (template_split_recursive_types_agreement wfΣ hInj hHeads hNorm hComparison declarations
   Γ (fix_context ds) Δ (fix_context es) ds es n m left right typedL typedR contexts
   evidence bounded earlier_types) as [answer [types_run types_correct]].
 destruct answer.
 - pose proof (types := proj1 types_correct eq_refl).
   pose proof (chains := template_split_definition_chains _ _ _ types).
   assert (body_contexts : ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, fix_context ds) (Δ ,,, fix_context es) ∥).
   { pose proof (origin_contexts_same_extension (sq wfΣ) (fix_context es) contexts (sq localR)) as [extended].
     destruct chains as [ch]. apply sq.
     exact (EC.ctx_moves_trans (ctx_moves_fix_context_chain wfΣ Γ ds es localL localR ch) extended). }
   assert (lengths : #|fix_context es| = #|fix_context ds|).
   { rw !fix_context_length. destruct types as [types]. symmetry. exact (All2_length types). }
   destruct (template_split_recursive_bodies_agreement wfΣ hInj hNorm declarations evidence
     Γ Δ ds es body_contexts (sq localL) lengths earlier_values
     ds n left es m right typedL typedR commonTypes commonBodies types bounded)
     as [answer [bodies_run bodies_correct]].
   exists answer. split.
   + unfold TemplateSplit.recursive_block. apply template_backend_and_true; [exact types_run|].
     cbn [template_split_definition_body_check] in bodies_run.
     rw !length_map. exact bodies_run.
   + exact bodies_correct.
 - exists false. split.
   + unfold TemplateSplit.recursive_block. apply template_backend_and_false. exact types_run.
   + split; [discriminate|]. intros [converted]. apply (proj2 types_correct).
     apply sq. eapply All2_impl; [exact converted|].
     intros d e [types [bodies [[index] [[names] sorts]]]].
     exact (conj index (conj names (sq types))).
Qed.
End Blocks.
End TemplateConversionTwoContextsBlockAgreement.

(** * [TemplateConversionTwoContextsCaseBranches] *)
From MetaRocq.PCUIC Require PCUICCtxInst PCUICEquality PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From Partial Require Util.
Module TemplateConversionTwoContextsCaseBranches.
Arguments existT {A P}.
(** Case branches retain their own predicate and binder contexts. Accepted
    parameter and return comparisons justify the common branch typing. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICCtxInst PCUICEquality PCUICAlphaAdmissible PCUICCases.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp PCUICRenameTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionAgreements.TemplateConversionCasePositive PCUICConversionCongruence PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_context_relevances_names Γ Δ (names : eq_context_upto_names Γ Δ) :
 TemplateSplit.context_relevances (map decl_name Γ) (map decl_name Δ) = true.
Proof.
 induction names; [reflexivity|]. depelim r;
   cbn [map TemplateSplit.context_relevances lazy_forallb2];
   change (binder_relevance na = binder_relevance na') in e;
   rw e ReflectEq.eqb_refl; exact IHnames.
Qed.

Definition template_split_case_branches Γ Δ ci md id (p p' : Ast.predicate Ast.term) :=
 let fix branches k (brs brs' : list (Ast.branch Ast.term)) : TemplateSplit.action bool :=
 match brs,brs' with
 | [],[] => TemplateSplit.pure (Some true)
 | br::brs,br'::brs' =>
   if TemplateSplit.context_relevances br.(Ast.bcontext) br'.(Ast.bcontext) then
     TemplateSplit.bind (TemplateSplit.pure (nth_error id.(Ast.Env.ind_ctors) k)) (fun cd =>
     TemplateSplit.bind (TemplateSplit.pure (template_branch_application ci md id p cd k br.(Ast.bcontext)))
       (fun left => let '(fields,result) := left in
     TemplateSplit.bind (TemplateSplit.pure (template_branch_application ci md id p' cd k br'.(Ast.bcontext)))
       (fun right => let '(fields',result') := right in
     TemplateSplit.and_then
       (TemplateSplit.compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
         (fields' ++ Δ) result' (template_relevance_sort ci.(ci_relevance)) br.(Ast.bbody) br'.(Ast.bbody))
       (fun _ => branches (S k) brs brs'))))
   else TemplateSplit.pure (Some false)
 | _,_ => TemplateSplit.pure (Some false)
 end in branches.

Section Branches.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations)
 (Γ Δ : context) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (ci : case_info) (md : mutual_inductive_body) (id : one_inductive_body)
 (p p' : predicate term) (c c' : term) (source source' : list (branch term)) (T U : term)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (typedL : ∥ typing Σ Γ (tCase ci p c source) T ∥)
 (typedR : ∥ typing Σ Γ (tCase ci p' c' source') U ∥)
 (own : ∥ typing Σ Δ (tCase ci p' c' source') U ∥)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (indices : ∥ conv_ctx_inst (typed_conv (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥)
 (returns : ∥ convSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
   (tUp p.(psort) (Sort.sup p.(psort) p'.(psort)) p.(preturn))
   (tUp p'.(psort) (Sort.sup p.(psort) p'.(psort)) p'.(preturn))
   (tSort (Sort.sup p.(psort) p'.(psort))) ∥)
 (raised_common : ∥ ∑ s, leq_sort (global_ext_constraints Σ) s p.(psort) ×
   leq_sort (global_ext_constraints Σ) s p'.(psort) ∥)
 (rawmd : Ast.Env.mutual_inductive_body) (rawid : Ast.Env.one_inductive_body)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let steps := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns steps).
Local Abbreviation csize cert := (certified_derivation_size _ cert).
Variable earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_case_branches_agreement brs : forall brs' k ctors n m
 (left : C.deep_branches Σ Γ ci md id p k ctors brs n)
 (right : C.deep_branches Σ Δ ci md id p' k ctors brs' m),
 ∥ All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
   (PCUICNormalSyntax.case_predicate_term ci md id p)) k ctors brs ∥ ->
 ∥ All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
   (PCUICNormalSyntax.case_predicate_term ci md id p')) k ctors brs' ∥ ->
 ∥ All2i (branch_judgement (Σ := Σ) Δ ci md id p' p'.(psort)
   (PCUICNormalSyntax.case_predicate_term ci md id p')) k ctors brs' ∥ ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
   (template_erased_predicate p) (template_erased_predicate p') k
   (map template_erased_branch brs) (map template_erased_branch brs')) (Some answer) /\
   (answer = true <-> ∥ ∑ typs, conv_branches
     (fun Ξ a b A => convSpec0 typing Σ Ξ  a b A) Γ p brs brs' typs ∥).
Proof.
 induction brs as [|br brs ih]; intros brs' k ctors n m left right judgesL judgesR judgesOwn bounded.
 - depelim left. depelim right. exists true. split; [constructor|].
   split; [intros; apply sq; exists []; constructor|reflexivity].
 - destruct ctors as [|cd ctors]; [depelim left|].
   destruct brs' as [|br' brs']; [depelim right|].
   pose (hd := map_squash fst (all2i_head_squash judgesL).1).
   pose (judgeL := map_squash snd (all2i_head_squash judgesL).1).
   pose (judgeR := (all2i_head_squash judgesR).1).
   pose (judgeOwn := (all2i_head_squash judgesOwn).1).
   pose (cbty := case_branch_type ci.(ci_ind) md id p br (PCUICNormalSyntax.case_predicate_term ci md id p) k cd).
   pose (ownCbty := case_branch_type ci.(ci_ind) md id p' br' (PCUICNormalSyntax.case_predicate_term ci md id p') k cd).
   assert (body_contexts : ∥ EC.ctx_moves (Σ := Σ) (Γ ,,, cbty.1) (Δ ,,, ownCbty.1) ∥).
   { destruct hd as [hd].
     pose proof (case_branch_ctx_conv (sq wfΣ) instances hd
       (branch_body_typing judgeL).2.2 (branch_body_typing judgeR).2.2
       (branch_context_wf judgeL) (branch_context_wf judgeR) typedL typedR indices) as [branches].
     pose proof (origin_contexts_same_extension (sq wfΣ) ownCbty.1 contexts (branch_context_wf judgeR)) as [extended].
     pose proof (branch_context_wf judgeL) as [localL].
     pose proof (branch_context_wf judgeR) as [localR]. apply sq.
     exact (EC.ctx_moves_trans (EC.ctx_moves_of_conv wfΣ localL localR branches) extended). }
   pose proof (common := branch_body_moved_raised (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) instances hd typedL typedR indices returns raised_common
     judgeL judgeR (branch_body_typing judgeR).1).
   depelim left. depelim right.
   assert (smaller : csize left3 + csize right3 < comparison_forest_size evidence.1).
   { change (S (csize left1 + csize left2 + csize left3 + csize left4) +
       S (csize right1 + csize right2 + csize right3 + csize right4) <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct (template_split_retained_argument_agreement declarations evidence earlier
     _ _ _ _ _ _ _ _ _ _ _ _ left3 right3 body_contexts common
     (template_split_origin_sorts wfΣ hInj hNorm body_contexts common
       (C.deep_normal_soundness Σ _ _ _ _ _ _ right3)
       (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ left3))
       (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ right3))) smaller)
     as [answer [compared correct]].
   assert (relevanceL : Sort.is_sprop s = Sort.is_sprop (template_relevance_sort ci.(ci_relevance))).
   { pose proof (branch_body_typing judgeL).2.1 as [sorted].
     pose proof (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ left3)) as ownSorted.
     pose proof (case_node_data (sq wfΣ) declared typedL) as [[_ [_ [side _]]]].
     rw (template_case_branch_relevance side).
     exact (sort_is_prop_unique wfΣ hNorm hInj ownSorted sorted). }
   assert (relevanceR : Sort.is_sprop s0 = Sort.is_sprop (template_relevance_sort ci.(ci_relevance))).
   { pose proof (branch_body_typing judgeOwn).2.1 as [sorted].
     pose proof (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ right3)) as ownSorted.
     pose proof (case_node_data (sq wfΣ) declared own) as [[_ [_ [side _]]]].
     rw (template_case_branch_relevance side).
     exact (sort_is_prop_unique wfΣ hNorm hInj ownSorted sorted). }
   assert (comparison : graph steps
     (split_compare (trans_local (Γ ,,, cbty.1)) (trans cbty.2)
       (template_relevance_sort ci.(ci_relevance)) (trans_local (Δ ,,, ownCbty.1)) (trans ownCbty.2)
       (template_relevance_sort ci.(ci_relevance)) (trans br.(bbody)) (trans br'.(bbody))) (Some answer)).
   { eapply template_split_compare_relevance; [exact relevanceL|exact relevanceR|exact compared]. }
   assert (names : TemplateSplit.context_relevances (map decl_name br.(bcontext)) (map decl_name br'.(bcontext)) = true).
   { destruct (branch_body_typing judgeL).2.2 as [cacheL].
     destruct (branch_body_typing judgeR).2.2 as [cacheR].
     apply template_split_context_relevances_names.
     eapply alpha_eq_trans; [exact cacheL|now apply alpha_eq_symmmetric]. }
   destruct (branch_body_typing judgeL).2.2 as [cacheL].
   destruct (branch_body_typing judgeOwn).2.2 as [cacheR].
   assert (left_context : trans_local (Γ ,,, cbty.1) = trans_local (inst_case_branch_context p br) ++ trans_local Γ).
   { change (trans_local (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ).
     rw (case_branch_context_eq cacheL). apply map_app. }
   assert (right_context : trans_local (Δ ,,, ownCbty.1) = trans_local (inst_case_branch_context p' br') ++ trans_local Δ).
   { change (trans_local (Δ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd) =
       trans_local (inst_case_branch_context p' br') ++ trans_local Δ).
     rw (case_branch_context_eq cacheR). apply map_app. }
   rw left_context right_context in comparison.
   assert (step_graph : forall result,
     exec (if answer then template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
       (template_erased_predicate p) (template_erased_predicate p') (S k)
       (map template_erased_branch brs) (map template_erased_branch brs') else TemplateSplit.pure (Some false)) result ->
     exec (template_split_case_branches (trans_local Γ) (trans_local Δ) ci rawmd rawid
       (template_erased_predicate p) (template_erased_predicate p') k
       (map template_erased_branch (br::brs)) (map template_erased_branch (br'::brs'))) result).
   { intros result tail. destruct hd as [hd].
     pose proof (case_node_data (sq wfΣ) declared typedL) as [[_ [_ [sideL _]]]].
     pose proof (case_node_data (sq wfΣ) declared own) as [[_ [_ [sideR _]]]].
     cbn [map template_split_case_branches template_erased_branch Ast.bcontext]. rw names.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd).
     cbn [option_map TemplateSplit.bind TemplateSplit.pure orec_bind].
     rw (template_case_branch_application wfΣ hd sideL block body cacheL)
       (template_case_branch_application wfΣ hd sideR block body cacheR).
     cbn [option_map TemplateSplit.bind TemplateSplit.pure orec_bind].
     unfold TemplateSplit.and_then. eapply template_backend_bind; [apply template_backend_compare; exact comparison|exact tail]. }
   destruct answer.
   + assert (tail_bound : csize left4 + csize right4 <= comparison_forest_size evidence.1).
     { change (S (csize left1 + csize left2 + csize left3 + csize left4) +
         S (csize right1 + csize right2 + csize right3 + csize right4) <= comparison_forest_size evidence.1) in bounded. lia. }
     destruct (ih brs' (S k) ctors _ _ left4 right4
       (all2i_head_squash judgesL).2 (all2i_head_squash judgesR).2 (all2i_head_squash judgesOwn).2 tail_bound)
       as [last [continued sound]].
     exists last. split; [apply step_graph; exact continued|]. split.
     * intro accepted. destruct (branch_comparison_alpha (proj1 correct eq_refl)
         (branch_body_typing judgeL).2.2 (branch_body_typing judgeR).2.2) as [entry].
       destruct (proj1 sound accepted) as [[types tail]]. apply sq. exists (cbty.2 :: types). constructor; assumption.
     * intro converted. apply (proj2 sound). exact (branch_comparisons_cons_inverse converted).2.
   + exists false. split; [apply step_graph; constructor|]. split; [discriminate|].
     intro converted. destruct (branch_comparisons_cons_inverse converted).1 as [[ty entry]].
     pose proof (branch_body_conversion_inverse (sq wfΣ) judgeL (sq entry)) as yes.
     discriminate (proj2 correct yes).
Qed.
End Branches.
End TemplateConversionTwoContextsCaseBranches.

(** * [TemplateConversionTwoContextsGlobalAgreement] *)
From MetaRocq.PCUIC Require PCUICConversionBoundary.
Module TemplateConversionTwoContextsGlobalAgreement.
Arguments existT {A P}.
(** Saturated global nodes compose metadata agreement and the dependent
    argument walk in the shared certificate order. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICSafeConversionView PCUICCertifiedComparisonOrder PCUICConversionCongruence TemplateConversionAgreements.TemplateConversionGlobalPositive TemplateConversionTwoContexts TemplateConversionSplitNeutrals.TemplateConversionTwoContextsDeclaredArguments TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsGlobalHeads TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section GlobalNodes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (Γ Δ : context) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation conversion := (fun Ξ a b A => convSpec0 typing Σ Ξ  a b A).

Variable earlier : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence ->
 template_split_value_agreement declarations child.

Theorem template_split_inductive_node_agreement ind inst args md id n T
 (declared : declared_inductive Σ ind md id)
 (hv : ind_var ind md id = None)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (typed : typing Σ Γ (tInd ind inst args) T)
 (left : C.deep_args Σ Γ args (List.rev (ind_telescope md id inst)) n)
 ind' inst' args' md' id' m U
 (declared' : declared_inductive Σ ind' md' id')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (own : typing Σ Δ (tInd ind' inst' args') U)
 (right : C.deep_args Σ Δ args' (List.rev (ind_telescope md' id' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer) /\
   (answer = true <->
     template_global_head_agree Σ (Ast.tInd ind inst) (Ast.tInd ind' inst') /\
     ∥ conv_ctx_inst conversion Γ args args' (List.rev (ind_telescope md id inst)) ∥).
Proof.
 apply template_split_global_node_agreement; [reflexivity|reflexivity|].
 intros [family instances]. subst ind'.
 apply (template_masked_none wfΣ ind md id inst inst' declared hv) in instances.
 assert (common_typed : ∥ typing Σ Γ (tInd ind inst' args') U ∥).
 { destruct contexts as [related]. apply sq.
   exact (EC.ctx_moves_typing wfΣ related own). }
 destruct (ind_right_arguments (sq wfΣ) eq_refl declared instances (sq typed) common_typed) as [common].
 pose proof (localL := (conv_boundary_ind_telescope (wfΣ := wfΣ) (typing_wf_local typed) declared consistent).1).
 pose proof (localR := (conv_boundary_ind_telescope (wfΣ := wfΣ) (typing_wf_local own) declared' consistent').1).
 assert (localL' : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id inst)))).
 { now rw List.rev_involutive. }
 assert (localR' : wf_local Σ (Δ ,,, List.rev (List.rev (ind_telescope md' id' inst')))).
 { now rw List.rev_involutive. }
 destruct (template_split_declared_arguments_from_shared_order wfΣ hInj hNorm declarations Γ Δ contexts evidence earlier
   _ _ args args' n m left right
   (Sort.super (subst_instance inst id.(ind_sort))) (tSort (subst_instance inst id.(ind_sort)))
   (Sort.super (subst_instance inst' id'.(ind_sort))) (tSort (subst_instance inst' id'.(ind_sort)))
   localL' localR' common bounded) as [answer [computed [correct shortcuts]]].
 rw !List.rev_involutive in computed.
 eexists _, _, answer. split.
 - exact (template_split_infer_bare_inductive wfΣ translated universes Γ ind inst md id declared).
 - split.
   + exact (template_split_infer_bare_inductive wfΣ translated universes Δ ind inst' md' id' declared').
   + split; [exact computed|]. split; [exact correct|].
     intro paired. apply shortcuts. exact (All2_map_inv paired).
Qed.

Theorem template_split_constructor_node_agreement ind k inst args md id cd n T
 (declared : declared_constructor Σ (ind,k) md id cd)
 (hv : ind_var ind md id = None)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (typed : typing Σ Γ (tConstruct ind k inst args) T)
 (left : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd inst)) n)
 ind' k' inst' args' md' id' cd' m U
 (declared' : declared_constructor Σ (ind',k') md' id' cd')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (common_typed : typing Σ Γ (tConstruct ind' k' inst' args') T)
 (own : typing Σ Δ (tConstruct ind' k' inst' args') U)
 (right : C.deep_args Σ Δ args' (List.rev (cstr_telescope ind' md' cd' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args'))) (Some answer) /\
   (answer = true <->
     template_global_head_agree Σ (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst') /\
     ∥ conv_ctx_inst conversion Γ args args' (List.rev (cstr_telescope ind md cd inst)) ∥).
Proof.
 apply template_split_global_node_agreement; [reflexivity|reflexivity|].
 intros [family [index instances]]. subst ind' k'.
 apply (template_masked_none wfΣ ind md id inst inst' (proj1 declared) hv) in instances.
 destruct (construct_right_arguments (sq wfΣ) eq_refl eq_refl declared instances (sq typed) (sq common_typed)) as [common].
 pose proof (localL := conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local typed) declared consistent).
 pose proof (localR := conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local own) declared' consistent').
 assert (localL' : wf_local Σ (Γ ,,, List.rev (List.rev (cstr_telescope ind md cd inst)))).
 { now rw List.rev_involutive. }
 assert (localR' : wf_local Σ (Δ ,,, List.rev (List.rev (cstr_telescope ind md' cd' inst')))).
 { now rw List.rev_involutive. }
 destruct (template_split_declared_arguments_from_shared_order wfΣ hInj hNorm declarations Γ Δ contexts evidence earlier
   _ _ args args' n m left right
   (subst_instance inst id.(ind_sort)) (subst_instance inst (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))
   (subst_instance inst' id'.(ind_sort)) (subst_instance inst' (cstr_concl ind.(inductive_mind) md' ind.(inductive_ind) cd'))
   localL' localR' common bounded) as [answer [computed [correct shortcuts]]].
 rw !List.rev_involutive in computed.
 eexists _, _, answer. split.
 - exact (template_split_infer_bare_constructor wfΣ translated universes Γ ind k inst md id cd declared consistent).
 - split.
   + exact (template_split_infer_bare_constructor wfΣ translated universes Δ ind k inst' md' id' cd' declared' consistent').
   + split; [exact computed|]. split; [exact correct|].
     intro paired. apply shortcuts. exact (All2_map_inv paired).
Qed.
End GlobalNodes.
End TemplateConversionTwoContextsGlobalAgreement.

(** * [TemplateConversionTwoContextsLocalModel] *)
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
Module TemplateConversionTwoContextsLocalModel.
Arguments existT {A P}.
(** Interpret local reduction and inference in the two-context checker.
    Comparison effects become diagonal comparisons in the caller's context. *)
Import TemplateConversion TemplateConversionPartial TemplateConversionVerdicts.TemplateConversionLocalModel TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".

Definition template_split_local_model declarations universes
    `{backend : template_split_backend declarations universes} : template_local_model declarations universes :=
  template_backend_local_model declarations universes (backend := backend).

End TemplateConversionTwoContextsLocalModel.

(** * [TemplateConversionTwoContextsNeutralValues] *)
From MetaRocq.PCUIC Require PCUICWfUniverses.
From MetaRocq.Template Require AstUtils.
From MetaRocq.SafeChecker Require TemplateConversionComparisonRanks.
Module TemplateConversionTwoContextsNeutralValues.
Arguments existT {A P}.
(** Positive values descend to neutral comparison using their retained
    source certificates, with no change of source context. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_not_product (t : Ast.term) : Prop :=
 match t with Ast.tProd _ _ _ => False | _ => True end.
Definition template_split_record_head declarations h : bool :=
 match h with
 | Ast.tInd ind _ => match template_inductive declarations ind with
   | Some (_,id) => template_eta_record id | None => false end
 | _ => false end.
Definition template_split_nonrecord declarations t : Prop :=
 template_split_record_head declarations (AstUtils.decompose_app t).1 = false.

Lemma template_split_nonproduct_match {X} A B (product : aname -> Ast.term -> Ast.term -> aname -> Ast.term -> Ast.term -> X)
 (mismatch other : X) (left : template_split_not_product A) (right : template_split_not_product B) :
 (match A, B with
  | Ast.tProd na dom cod, Ast.tProd nb dom' cod' => product na dom cod nb dom' cod'
  | Ast.tProd _ _ _, _ | _, Ast.tProd _ _ _ => mismatch
  | _, _ => other end) = other.
Proof. destruct A; try contradiction; destruct B; try contradiction; reflexivity. Qed.

Section Execution.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_neutral_value_step Γ Δ A B s r t u answer
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (left_nonproduct : template_split_not_product A) (right_nonproduct : template_split_not_product B)
 (left_nonrecord : template_split_nonrecord declarations A) (right_nonrecord : template_split_nonrecord declarations B)
 (left_shape : match t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (right_shape : match u with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
 (type_left : graph body (split_local (request_whnf Γ A)) (Some A))
 (type_right : graph body (split_local (request_whnf Δ B)) (Some B))
 (term_left : graph body (split_local (request_whnf Γ t)) (Some t))
 (term_right : graph body (split_local (request_whnf Δ u)) (Some u))
 (neutral : graph body (split_neutral Γ Δ t u) (Some answer)) :
 graph body (split_compare Γ A s Δ B r t u) (Some answer).
Proof.
 destruct (template_partial_shortcut t u) eqn:shortcut.
 - pose proof (accepted := template_split_neutral_shortcut declarations universes Γ Δ t u shortcut).
   pose proof (same := graph_functional body (split_neutral Γ Δ t u) _ _ neutral accepted).
   injection same as ->. apply template_backend_compare_shortcut. exact shortcut.
 - apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
   change (orec_returns body (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) (Some answer)).
   unfold TemplateSplit.compare_step. rw shortcut nonproof (template_native_disjoint_stopped declarations universes Γ t u term_left).
   eapply template_backend_bind; [apply template_backend_head; exact type_left|].
   eapply template_backend_bind; [apply template_backend_head; exact type_right|].
   rw (template_split_nonproduct_match A B _ _ _ left_nonproduct right_nonproduct).
   eapply template_backend_bind; [apply template_backend_head; exact term_left|].
   eapply template_backend_bind; [apply template_backend_head; exact term_right|].
   unfold template_split_nonrecord in left_nonrecord, right_nonrecord.
   destruct (AstUtils.decompose_app A) as [h args] eqn:headA.
   destruct (AstUtils.decompose_app B) as [g args'] eqn:headB.
   cbn [fst] in left_nonrecord, right_nonrecord.
   fold (template_split_record_head declarations h) (template_split_record_head declarations g).
   rw left_nonrecord right_nonrecord. cbn.
   destruct t; try contradiction left_shape; destruct u; try contradiction right_shape;
     apply template_backend_neutral; exact neutral.
Qed.
End Execution.

Section PositiveTypes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.

Lemma template_split_positive_type_shape Γ A
 (positive : declarative_positive_type Σ Γ A) :
 template_split_not_product (trans A) /\ template_split_nonrecord declarations (trans A).
Proof using wfΣ translated gc pc pst.
 destruct positive as [s|ind inst args md id declared nonrecord relevance|A s neutral typed relevance].
 - split; [exact I|reflexivity].
 - split.
   + destruct args; exact I.
   + unfold template_split_nonrecord. cbn [trans].
     rw (AstUtils.decompose_app_mkApps (Ast.tInd _ _) _ eq_refl).
     cbn [fst template_split_record_head].
     exact (template_view_nonrecord _ _ translated _ _ _ declared nonrecord).
 - pose proof (shape := template_certified_neutral_type_head_only Γ A neutral).
   split.
   + pose proof (not_former := template_neutral_type_head_not_former _ shape).
     destruct (trans A); exact I || contradiction.
   + unfold template_split_nonrecord, template_neutral_type_head in *.
     destruct (AstUtils.decompose_app (trans A)) as [h args].
     destruct h; exact eq_refl || contradiction.
Qed.
End PositiveTypes.

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_retained_stopped_type (p : view_problem (Σ := Σ)) certificate evidence
 (value : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate)
 (bounded : comparison_certificate_size certificate <= comparison_forest_size evidence.1)
 (normal : ∥ C.whnf Σ p.(problem_context) p.(problem_type) ∥)
 (earlier : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 graph body (split_local (request_whnf (trans_local p.(problem_context)) (trans p.(problem_type))))
   (Some (trans p.(problem_type))).
Proof.
 unfold view_problem_represents in represented. rw value in represented.
 destruct represented as [[s [n [nA [cert [relevance ->]]]]]|[S [shape [n [cert ->]]]]].
 - destruct (template_retained_value_heads _ cert (eq_trans relevance nonproof)) as [[query smaller] _].
   assert (lower : template_partial_evidence_lt
     (template_task_forest (task_head _ _ query), template_task_syntax (task_head _ _ query)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (template_head_task_size query < comparison_forest_size evidence.1).
     change (certified_derivation_size _ cert <= comparison_forest_size evidence.1) in bounded. lia. }
   destruct p.(problem_type_sorted) as [typed].
   pose proof (computed := earlier _ _ query lower _ typed
     ltac:(exists (Sort.super p.(problem_sort)); split;
       [exact (type_Sort Σ _ _ (typing_wf_local typed) (PCUICWfUniverses.typing_wf_sort wfΣ typed))
       |constructor; destruct p.(problem_sort); reflexivity])).
   destruct normal as [normal].
   pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
     (C.dn_red_refl Σ _ _) normal).
   now rw same in computed.
 - rw shape. apply template_backend_whnf_sort.
Qed.

Lemma template_split_retained_neutral_pair (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (frame : origin_neutral_frame parent) :
 exists residual, template_partial_represents
   (partial_neutral_between parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 pose proof (lower := origin_neutral_problem_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent value (origin_frame_nonproof parent frame) supported
   ((origin_frame_positive parent frame) value) ((origin_frame_own_positive parent frame) value)
   (origin_frame_left parent frame) (origin_frame_own_right parent frame)).
 destruct (template_partial_comparison_lower _ _ (template_simulation_origin_lower _ _ lower)) as [_ select].
 destruct (select evidence represented) as [[forest syntax] [[selected syntax_zero] smaller]].
 exists (forest, syntax). split; [|exact smaller]. split; [|exact syntax_zero].
 destruct selected as [left [right [-> [left_rep right_rep]]]].
 change (exists n A s (cert : C.deep_neutral Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) n A s), left = pack_comparison_certificate cert) in left_rep.
 change (exists n A s (cert : C.deep_neutral Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) n A s), right = pack_comparison_certificate cert) in right_rep.
 destruct left_rep as [n [A [s [certL ->]]]]; destruct right_rep as [m [B [r [certR ->]]]].
 exists n, m, A, B, s, r, certL, certR. reflexivity.
Qed.
End Certificates.

Section ValueAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.

Theorem template_split_positive_neutral_value_agreement (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (frame : origin_neutral_frame parent)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_neutrals : forall Γ Δ t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (template_split_retained_neutral_pair wfΣ hInj hHeads hNorm hComparison parent evidence represented value frame)
   as [residual [selected smaller]].
 destruct (earlier_neutrals _ _ _ _ residual selected smaller parent.(request_origin).(origin_contexts))
   as [answer [computed [accepts rejects]]].
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (left_bound : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 assert (right_bound : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <=
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 pose proof (nonproof := origin_frame_nonproof parent frame).
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 pose proof (positive := origin_frame_positive parent frame value).
 pose proof (own_positive := origin_frame_own_positive parent frame value).
 pose proof (left_type_head := proj1 (positive_type_head (sq wfΣ) positive)).
 pose proof (right_type_head := proj1 (positive_type_head (sq wfΣ) own_positive)).
 pose proof (left_head := origin_frame_left parent frame).
 pose proof (right_head := origin_frame_own_right parent frame).
 assert (left_normal : ∥ C.whnf Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) ∥).
 { destruct left_head as [head]. exact (sq (C.dn_whnf_ne Σ _ _ head)). }
 assert (right_normal : ∥ C.whnf Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) ∥).
 { destruct right_head as [head]. exact (sq (C.dn_whnf_ne Σ _ _ head)). }
 pose proof (type_left := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_type_head earlier_heads).
 pose proof (type_right := template_split_retained_stopped_type wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_type_head earlier_heads).
 pose proof (term_left := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   parent.(origin_request) left evidence value nonproof left_rep left_bound left_normal earlier_heads).
 pose proof (term_right := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   (origin_problem parent.(request_origin)) right evidence value own_nonproof right_rep right_bound right_normal earlier_heads).
 exists answer. split.
 - destruct positive as [positive], own_positive as [own_positive].
   destruct (template_split_positive_type_shape wfΣ translated _ _ positive) as [nonproduct nonrecord].
   destruct (template_split_positive_type_shape wfΣ translated _ _ own_positive) as [own_nonproduct own_nonrecord].
   destruct left_head as [left_head], right_head as [right_head].
   eapply template_split_neutral_value_step.
   + now rw nonproof.
   + exact nonproduct.
   + exact own_nonproduct.
   + exact nonrecord.
   + exact own_nonrecord.
   + exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ left_head)).
   + exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ right_head)).
   + exact type_left.
   + exact type_right.
   + exact term_left.
   + exact term_right.
   + exact computed.
 - split.
   + intro yes. destruct parent.(origin_request).(problem_left_typed) as [typed_left].
     destruct parent.(origin_request).(problem_right_typed) as [typed_right].
     exact (accepts yes _ _ typed_left typed_right).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     destruct positive as [positive].
     exact (neutral_conversion_agreement (sq hComparison) positive left_head
       (origin_frame_common_right parent frame value) converted).
Qed.
End ValueAgreement.

(** The annotated checker supplies only logical evidence about exposed heads.
    Executions below still use the raw checker and the retained forest. *)
Definition template_split_value_neutral_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence) :
 option (origin_neutral_frame parent).
Proof.
 assert (supported : origin_forest_supported parent).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 exact (try_origin_neutral_frame (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   (complete_view_attempt (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)))
   parent supported).
Defined.

Section NeutralTypes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_retained_neutral_type_pair (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (left_head : ∥ C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥)
 (right_head : ∥ C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥) :
 exists residual, template_partial_represents (Σ := Σ)
   (partial_neutral_between p.(types_left).(problem_context) p.(types_right).(problem_context)
     p.(types_left).(problem_left) p.(types_right).(problem_left)) residual /\
   template_partial_evidence_lt residual evidence.
Proof.
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (positiveL : ∥ declarative_positive_type Σ p.(types_left).(problem_context) p.(types_left).(problem_type) ∥).
 { rw p.(types_left_shape). apply sq. constructor. }
 assert (positiveR : ∥ declarative_positive_type Σ p.(types_right).(problem_context) p.(types_right).(problem_type) ∥).
 { rw p.(types_right_shape). apply sq. constructor. }
 assert (supportedL : view_problem_supported p.(types_left)).
 { apply sq. exists left. exact left_rep. }
 assert (supportedR : view_problem_supported p.(types_right)).
 { apply sq. exists right. exact right_rep. }
 pose proof (left_lower := neutral_problem_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   p.(types_left) p.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape))
   supportedL positiveL left_head).
 pose proof (right_lower := neutral_problem_lower (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   p.(types_right) p.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape))
   supportedR positiveR right_head).
 destruct (proj2 left_lower left left_rep) as [left' [representedL smallerL]].
 destruct (proj2 right_lower right right_rep) as [right' [representedR smallerR]].
 change (exists n A s (cert : C.deep_neutral Σ p.(types_left).(problem_context)
   p.(types_left).(problem_left) n A s), left' = pack_comparison_certificate cert) in representedL.
 change (exists n A s (cert : C.deep_neutral Σ p.(types_right).(problem_context)
   p.(types_right).(problem_left) n A s), right' = pack_comparison_certificate cert) in representedR.
 destruct representedL as [n [A [s [certL sameL]]]].
 destruct representedR as [m [B [r [certR sameR]]]].
 exists ([left'; right'], 0). split.
 - split; [|reflexivity]. exists n, m, A, B, s, r, certL, certR. now rw sameL sameR.
 - left. cbn [fst]. rw forest. cbn [comparison_forest_size].
   unfold comparison_certificate_lt in smallerL, smallerR. lia.
Qed.

Theorem template_split_neutral_types_agreement (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (left_head : ∥ C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥)
 (right_head : ∥ C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_neutrals : forall Γ Δ t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p.
Proof.
 destruct (template_split_retained_neutral_type_pair p evidence represented left_head right_head)
   as [residual [selected smaller]].
 destruct (earlier_neutrals _ _ _ _ residual selected smaller p.(types_contexts))
   as [answer [computed [accepts rejects]]].
 pose proof (template_type_origin_left p) as [typedL].
 pose proof (template_type_origin_right p) as [typedR].
 pose proof (template_type_origin_right_common wfΣ p) as [typedCommon].
 assert (common_head : ∥ C.whne Σ p.(types_left).(problem_context) p.(types_right).(problem_left) ∥).
 { eapply (positive_neutral_context_conversion (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)).
   - exact (sq typedR).
   - exact (sq (type_Sort Σ _ _ (typing_wf_local typedR) (typing_wf_sort wfΣ typedR))).
   - exact right_head.
   - apply sq. constructor.
   - destruct p.(types_right_sort); reflexivity.
   - destruct p.(types_contexts) as [contexts]. apply sq.
     exact (EC.ctx_moves_sym contexts).
   - exact (sq (typing_wf_local typedL)). }
 assert (verdict : answer = true <-> ∥ PCUICConversionChain.Chain Σ p.(types_left).(problem_context)
   p.(types_left).(problem_left) p.(types_right).(problem_left) ∥).
 { split.
   - intro yes. destruct (accepts yes _ _ typedL typedCommon) as [converted]. apply sq.
     exact (PCUICConversionChain.chain_cons (_; converted) (PCUICConversionChain.chain_nil _ _ _)).
   - intros [chain]. destruct answer; [reflexivity|]. exfalso. apply (rejects eq_refl).
     destruct left_head as [wl], common_head as [wc].
     destruct (PCUICChainCollapse.chain_neutral_collapse wfΣ hNorm hInj typedL wl wc chain)
       as [r converted].
     exact (neutral_conversion_agreement (sq hComparison) (dpt_sort Σ _ r)
       (sq wl) (sq wc) (sq converted)). }
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (boundL : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 assert (boundR : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 destruct left_head as [left_head], right_head as [right_head].
 pose proof (runL := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_left) left evidence p.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape)) left_rep boundL
   (sq (C.dn_whnf_ne Σ _ _ left_head)) earlier_heads).
 pose proof (runR := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_right) right evidence p.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape)) right_rep boundR
   (sq (C.dn_whnf_ne Σ _ _ right_head)) earlier_heads).
 unfold template_split_type_agreement. exists answer. split; [|exact verdict].
 eapply template_split_neutral_value_step.
 - reflexivity.
 - exact I.
 - exact I.
 - reflexivity.
 - reflexivity.
 - exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ left_head)).
 - exact (template_neutral_type_head_not_former _ (template_certified_neutral_type_head_only _ _ right_head)).
 - apply template_backend_whnf_sort.
 - apply template_backend_whnf_sort.
 - exact runL.
 - exact runR.
 - exact computed.
Qed.
End NeutralTypes.

Definition template_split_neutral_type_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ)) :
 option (∥ C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥ *
   ∥ C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥).
Proof.
 pose (guards := complete_view_attempt
   (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison))).
 destruct (guarded_neutral_head_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   p.(types_left).(problem_left) p.(types_left).(problem_left_typed)) as [left|]; [|exact None].
 destruct (guarded_neutral_head_typed_using (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) guards
   p.(types_right).(problem_left) p.(types_right).(problem_left_typed)) as [right|]; [|exact None].
 exact (Some (left, right)).
Defined.
End TemplateConversionTwoContextsNeutralValues.

(** * [TemplateConversionTwoContextsConstructors] *)
From MetaRocq.PCUIC Require PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound.
From MetaRocq.SafeChecker Require PCUICConstructorComparison.
Module TemplateConversionTwoContextsConstructors.
Arguments existT {A P}.
(** Constructor values compare their retained dependent arguments in the
    two source contexts. Nonrecord constructor injectivity supplies rejection. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICCtxInst PCUICConversionBoundary PCUICEquality.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionAgreements.TemplateConversionGlobalPositive TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope TemplateConversionPartialProofs.TemplateConversionPartialSimulation PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence PCUICConstructorComparison TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsLocalModel TemplateConversionTwoContextsNeutralValues TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsGlobalAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries TemplateConversionHeadRanks.TemplateConversionRank PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Constructors.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_nonrecord_inductive ind md id inst args
 (declared : declared_inductive Σ ind md id) (nonrecord : eta_record id = false) :
 template_split_nonrecord declarations (trans (tInd ind inst args)).
Proof using wfΣ translated gc pc pst.
 unfold template_split_nonrecord. cbn [trans].
 rw (AstUtils.decompose_app_mkApps (Ast.tInd _ _) _ eq_refl).
 cbn [fst template_split_record_head].
 exact (template_view_nonrecord _ _ translated _ _ _ declared nonrecord).
Qed.

Lemma template_split_constructor_value_graph Γ Δ ind inst params own_inst own_params
 k k' u u' args args' s r md id answer
 (declared : declared_inductive Σ ind md id) (nonrecord : eta_record id = false)
 (nonproof : Sort.is_sprop s = false)
 (computed : graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind k' u' args'))) (Some answer)) :
 graph body (split_compare (trans_local Γ) (trans (tInd ind inst params)) s
   (trans_local Δ) (trans (tInd ind own_inst own_params)) r
   (trans (tConstruct ind k u args)) (trans (tConstruct ind k' u' args'))) (Some answer).
Proof.
 apply template_split_neutral_value_step.
 - now rw nonproof.
 - destruct params; exact I.
 - destruct own_params; exact I.
 - exact (template_split_nonrecord_inductive _ _ _ _ _ declared nonrecord).
 - exact (template_split_nonrecord_inductive _ _ _ _ _ declared nonrecord).
 - destruct args; exact I.
 - destruct args'; exact I.
 - apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
 - apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
 - apply (template_partial_simulate_constructor declarations universes (model := template_split_local_model declarations universes)).
 - apply (template_partial_simulate_constructor declarations universes (model := template_split_local_model declarations universes)).
 - exact computed.
Qed.

Theorem template_split_constructor_agreement (parent : origin_view_problem (Σ := Σ))
 ind k inst args k' inst' args' md id cd cd' result_inst params own_inst own_params
 (shape : parent.(origin_request).(problem_left) = tConstruct ind k inst args)
 (right_shape : parent.(origin_request).(problem_right) = tConstruct ind k' inst' args')
 (type_shape : parent.(origin_request).(problem_type) = tInd ind result_inst params)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind own_inst own_params)
 (declared : declared_constructor Σ (ind,k) md id cd)
 (declared' : declared_constructor Σ (ind,k') md id cd')
 (nonrecord : eta_record id = false)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t)))
     (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as [left]. rw shape in left.
 pose proof parent.(origin_request).(problem_right_typed) as [common]. rw right_shape in common.
 pose proof parent.(request_origin).(origin_right_typed) as [own]. rw right_shape in own.
 destruct (construct_node_data (sq wfΣ) declared (sq left)) as [[consistent _]].
 destruct (construct_node_data (sq wfΣ) declared' (sq own)) as [[consistent' _]].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [representedL representedR]]]] syntax].
 destruct (retained_constructor_arguments (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(origin_request) ind k inst args md id cd result_inst params
   shape type_shape declared nonrecord value nonproof certL representedL) as [n [argsL smallerL]].
 destruct (retained_constructor_arguments (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   (origin_problem parent.(request_origin)) ind k' inst' args' md id cd' own_inst own_params
   right_shape own_shape declared' nonrecord value own_nonproof certR representedR) as [m [argsR smallerR]].
 assert (bounded : certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
   comparison_forest_size evidence.1).
 { rw forest. change (certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   change (certified_derivation_size _ argsL < comparison_certificate_size certL) in smallerL.
   change (certified_derivation_size _ argsR < comparison_certificate_size certR) in smallerR. lia. }
 destruct (ind_var ind md id) as [v|] eqn:hv.
 - destruct (template_split_movable_constructor_node_agreement wfΣ hInj hHeads hNorm hComparison
     declarations evidence earlier_heads earlier_types earlier translated
     parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
     parent.(request_origin).(origin_contexts)
     ind k inst args md id cd v n _ declared hv consistent left argsL
     ind k' inst' args' md id cd' m _ declared' consistent' common own argsR bounded)
     as [answer [computed correct]].
   exists answer. split.
   + rw shape right_shape type_shape own_shape.
     exact (template_split_constructor_value_graph _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (proj1 declared) nonrecord nonproof computed).
   + split.
     * intro accepted. destruct (proj1 correct accepted) as [[family [index instances]] walk].
       cbn in index, instances. subst k'. rw shape right_shape.
       destruct (construct_field_alignment (sq wfΣ) (sq hInj) (sq hNorm) declared (sq left) (sq common))
         as [[moved alignedT]].
       refine (construct_alignment_forward (sq wfΣ) (sq moved) _).
       exact (construct_conversion (sq wfΣ) eq_refl eq_refl declared (sq left) (sq alignedT)
         (instance_comparison_refl eq_refl) walk).
     * intro converted.
       assert (index : k = k').
       { destruct (Nat.eq_dec k k') as [same|different]; [exact same|]. exfalso.
         pose proof parent.(origin_request).(problem_type_sorted) as sorted.
         rw type_shape in left, common, sorted, converted.
         rw shape right_shape in converted.
         exact (distinct_constructors_refuted (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
           eq_refl eq_refl declared declared' nonrecord different nonproof (sq left) (sq common) sorted converted). }
       subst k'.
       assert (instances : template_masked_compare universes ind inst inst' = Some true).
       { pose proof left as left_at_family. pose proof common as right_at_family.
         rw type_shape in left_at_family, right_at_family.
         pose proof (constructor_instance_at_family (sq wfΣ) (sq hInj) (sq hNorm) _ _ _ _ _ _ _ left_at_family) as left_instances.
         pose proof (constructor_instance_at_family (sq wfΣ) (sq hInj) (sq hNorm) _ _ _ _ _ _ _ right_at_family) as right_instances.
         rw (node_instance_eqb_declared (sq wfΣ) _ _ (proj1 declared)) in left_instances.
         rw (node_instance_eqb_declared (sq wfΣ) _ _ (proj1 declared)) in right_instances.
         unfold PCUICDeepNormal.iota_instance_eqb in left_instances, right_instances. rw hv in left_instances, right_instances.
         apply (template_masked_some wfΣ ind md id v inst inst' (proj1 declared) hv).
         eapply PCUICNormalFormEquality.normal_form_eqb_trans; [exact left_instances|].
         apply PCUICNormalFormEquality.normal_form_eqb_sym. exact right_instances. }
       apply (proj2 correct). split.
       -- exact (conj eq_refl (conj eq_refl instances)).
       -- rw shape right_shape in converted.
          destruct (construct_field_alignment (sq wfΣ) (sq hInj) (sq hNorm) declared (sq left) (sq common))
            as [[moved alignedT]].
          pose proof (construct_alignment_backward (sq wfΣ) (sq moved) converted) as [converted'].
          destruct (construct_arguments_conversion_inverse (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
            eq_refl eq_refl declared nonrecord nonproof (instance_comparison_refl eq_refl) (sq left) (sq alignedT)
            parent.(origin_request).(problem_type_sorted) (sq converted')) as [walk].
          apply sq. exact (conv_ctx_inst_impl walk (fun _ _ _ d => d.1)).
 - destruct (template_split_constructor_node_agreement wfΣ hInj hNorm translated
     parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
     parent.(request_origin).(origin_contexts) evidence earlier
     ind k inst args md id cd n _ declared hv consistent left argsL
     ind k' inst' args' md id cd' m _ declared' consistent' common own argsR bounded)
     as [answer [computed correct]].
   exists answer. split.
   + rw shape right_shape type_shape own_shape.
     exact (template_split_constructor_value_graph _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
       (proj1 declared) nonrecord nonproof computed).
   + split.
     * intro accepted. destruct (proj1 correct accepted) as [[family [index instances]] walk].
       cbn in index, instances. subst k'. rw shape right_shape.
       exact (construct_conversion (sq wfΣ) eq_refl eq_refl declared (sq left) (sq common)
         (proj1 (template_masked_none wfΣ ind md id inst inst' (proj1 declared) hv) instances) walk).
     * intro converted.
       assert (index : k = k').
       { destruct (Nat.eq_dec k k') as [same|different]; [exact same|]. exfalso.
         pose proof parent.(origin_request).(problem_type_sorted) as sorted.
         rw type_shape in left, common, sorted, converted.
         rw shape right_shape in converted.
         exact (distinct_constructors_refuted (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
           eq_refl eq_refl declared declared' nonrecord different nonproof (sq left) (sq common) sorted converted). }
       subst k'.
       assert (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst').
       { pose proof left as left_at_family. pose proof common as right_at_family.
         rw type_shape in left_at_family, right_at_family.
         pose proof (constructor_instance_at_family (sq wfΣ) (sq hInj) (sq hNorm) _ _ _ _ _ _ _ left_at_family) as left_instances.
         pose proof (constructor_instance_at_family (sq wfΣ) (sq hInj) (sq hNorm) _ _ _ _ _ _ _ right_at_family) as right_instances.
         rw (node_instance_eqb_declared (sq wfΣ) _ _ (proj1 declared)) in left_instances.
         rw (node_instance_eqb_declared (sq wfΣ) _ _ (proj1 declared)) in right_instances.
         unfold PCUICDeepNormal.iota_instance_eqb in left_instances, right_instances. rw hv in left_instances, right_instances.
         apply normal_instance_eqb_spec in left_instances. apply normal_instance_eqb_spec in right_instances.
         transitivity result_inst; [exact left_instances|now symmetry]. }
       apply (proj2 correct). split.
       -- exact (conj eq_refl (conj eq_refl (proj2 (template_masked_none wfΣ ind md id inst inst' (proj1 declared) hv) instances))).
       -- rw shape right_shape in converted.
         destruct (construct_arguments_conversion_inverse (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
           eq_refl eq_refl declared nonrecord nonproof instances (sq left) (sq common)
           parent.(origin_request).(problem_type_sorted) converted) as [walk].
         apply sq. exact (conv_ctx_inst_impl walk (fun _ _ _ d => d.1)).
Qed.
End Constructors.

Record template_split_constructor_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_constructor_ind : inductive;
 split_constructor_index : nat;
 split_constructor_right_index : nat;
 split_constructor_left_instance : Instance.t;
 split_constructor_left_arguments : list term;
 split_constructor_right_instance : Instance.t;
 split_constructor_right_arguments : list term;
 split_constructor_block : mutual_inductive_body;
 split_constructor_body : one_inductive_body;
 split_constructor_decl : constructor_body;
 split_constructor_right_decl : constructor_body;
 split_constructor_result_instance : Instance.t;
 split_constructor_result_arguments : list term;
 split_constructor_own_instance : Instance.t;
 split_constructor_own_arguments : list term;
 split_constructor_left_shape : parent.(origin_request).(problem_left) =
   tConstruct split_constructor_ind split_constructor_index
     split_constructor_left_instance split_constructor_left_arguments;
 split_constructor_right_shape : parent.(origin_request).(problem_right) =
   tConstruct split_constructor_ind split_constructor_right_index
     split_constructor_right_instance split_constructor_right_arguments;
 split_constructor_type_shape : parent.(origin_request).(problem_type) =
   tInd split_constructor_ind split_constructor_result_instance split_constructor_result_arguments;
 split_constructor_own_shape : parent.(request_origin).(origin_type) =
   tInd split_constructor_ind split_constructor_own_instance split_constructor_own_arguments;
 split_constructor_declared : declared_constructor Σ (split_constructor_ind, split_constructor_index)
   split_constructor_block split_constructor_body split_constructor_decl;
 split_constructor_right_declared : declared_constructor Σ (split_constructor_ind, split_constructor_right_index)
   split_constructor_block split_constructor_body split_constructor_right_decl;
 split_constructor_nonrecord : eta_record split_constructor_body = false
}.

(** This classifier only selects proof data. Runtime comparison continues
    to use the erased declarations and the two source contexts. *)
Definition template_split_constructor_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_constructor_frame parent).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tConstruct ind k inst args => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tConstruct ind' k' inst' args' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tInd result_ind result_inst params => fun type_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tInd own_ind own_inst own_params => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ind' ind) eqn:family; [|exact None].
 destruct (eqb result_ind ind) eqn:result_family; [|exact None].
 destruct (eqb own_ind ind) eqn:own_family; [|exact None].
 destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
 destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|exact None].
 destruct (nth_error id.(ind_ctors) k') as [cd'|] eqn:ctor'; [|exact None].
 destruct (eta_record id) eqn:nonrecord; [exact None|].
 assert (declared : declared_constructor Σ (ind,k) md id cd).
 { split; [|exact ctor]. apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 assert (declared' : declared_constructor Σ (ind,k') md id cd').
 { split; [exact (proj1 declared)|exact ctor']. }
 apply ReflectEq.eqb_eq in family.
 apply ReflectEq.eqb_eq in result_family. apply ReflectEq.eqb_eq in own_family.
 subst ind' result_ind own_ind.
 exact (Some {| split_constructor_left_shape := shape; split_constructor_right_shape := right_shape;
   split_constructor_type_shape := type_shape; split_constructor_own_shape := own_shape;
   split_constructor_declared := declared; split_constructor_right_declared := declared';
   split_constructor_nonrecord := nonrecord |}).
Defined.

Theorem template_split_constructor_frame_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 (translated : template_environment_view Σ declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (frame : template_split_constructor_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t)))
     (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct frame. eapply template_split_constructor_agreement; [eassumption..|exact earlier_heads|exact earlier_types|exact earlier].
Qed.
End TemplateConversionTwoContextsConstructors.

(** * [TemplateConversionTwoContextsCaseScrutinees] *)
Module TemplateConversionTwoContextsCaseScrutinees.
Arguments existT {A P}.
(** Case components are typed independently of the two nodes' result types.
    Relevant scrutinees retain a bounded neutral head certificate. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICEquality PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICConversionBoundary PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICConversionCongruence TemplateConversionHeadRanks.TemplateConversionRank PCUICCertifiedComparisonOrder.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionComparisonRanks.TemplateConversionNeutralProgress PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsLocalModel TemplateConversionPartialProofs.TemplateConversionPartialSimulation TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsConstructors TemplateConversionSplitNeutrals.TemplateConversionTwoContextsSpineAgreement PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_split_case_right_parameters {Γ ci p p' c c' brs brs' md id T U}
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (left : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (right : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥) :
 ∥ ctx_inst (typing Σ) Γ (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥.
Proof.
 destruct (case_instance_consistent (sq wfΣ) declared left) as [cu].
 destruct (case_instance_consistent (sq wfΣ) declared right) as [cu'].
 destruct (case_parameters (sq wfΣ) declared right) as [walk].
 destruct left as [left]. apply sq.
 assert (reverse : cmp_universe_instance (compare_universe Σ Conv) p'.(puinst) p.(puinst)) by now symmetry.
 unfold ind_telescope in walk |- *.
 exact (ctx_inst_instances (wfΣ := wfΣ) (conv_boundary_ind_lookup declared) cu' cu
   reverse (typing_wf_local left) (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) walk).
Qed.

Lemma template_split_case_right_scrutinee {Γ ci p p' c c' brs brs' md id T U}
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (left : ∥ typing Σ Γ (tCase ci p c brs) T ∥)
 (right : ∥ typing Σ Γ (tCase ci p' c' brs') U ∥)
 (indices : ∥ conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ  a b A) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) ∥) :
 ∥ typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ∥.
Proof.
 destruct (case_instance_consistent (sq wfΣ) declared left) as [cu].
 destruct (case_instance_consistent (sq wfΣ) declared right) as [cu'].
 destruct (case_scrutinee (sq wfΣ) declared left) as [typedL].
 destruct (case_scrutinee (sq wfΣ) declared right) as [typedR].
 destruct (case_scrutinee_sorting (sq wfΣ) declared left) as [sorted].
 destruct indices as [walk]. apply sq. eapply type_Conv; [exact typedR|exact sorted|].
 eapply conv_Sym. eapply conv_Ind;
   [exact (typing_wf_local typedL)|exact declared|exact cu|exact cu'|exact instances|exact walk].
Qed.

End Typing.

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize cert := (certified_derivation_size _ cert).
Definition template_split_neutral_stop_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ t _ _ _ => fun cert =>
     ∑ stopped : C.whne Σ Γ t, csize stopped < csize cert
 | _ => fun _ => unit
 end cert.

Lemma template_split_retained_neutral_stop j (cert : C.certified_derivation Σ j) :
 template_split_neutral_stop_statement j cert.
Proof.
 induction cert; cbn [template_split_neutral_stop_statement] in *; try exact tt.
 all: try match goal with
 | stopped : C.certified_derivation Σ (C.nj_whne _ _) |- _ =>
   exists stopped;
   match goal with |- _ < certified_derivation_size _ ?parent =>
     apply (comparison_certificate_child_smaller (pack_comparison_certificate stopped) (pack_comparison_certificate parent))
   end;
   unfold comparison_certificate_child;
   cbv beta iota zeta delta [pack_comparison_certificate comparison_certificate_children];
   cbn [List.In]; auto 12
 end.
 - exists (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr _ cert1 cert2 e cert3).
   change (S (csize cert1 + csize cert2 + csize cert3) <
     S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)).
   pose proof (certified_derivation_size_positive _ cert4). lia.
 - exists (C.dn_whne_case_empty Σ Γ ci p c [] mdecl idecl d e0 e eq_refl t0).
   change (1 < S (csize cert1 + csize cert2 + csize cert3 + csize cert4)).
   pose proof (certified_derivation_size_positive _ cert1). lia.
 - destruct IHcert as [stopped smaller]. exists stopped.
   change (csize stopped < S (csize cert)). lia.
 - destruct IHcert1 as [stopped smaller]. exists stopped.
   change (csize stopped < S (csize cert1 + csize cert2)). lia.
Qed.
End Certificates.

Section NeutralComparison.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize cert := (certified_derivation_size _ cert).

Theorem template_split_case_neutral_scrutinees Γ Δ t u ind inst params inst' params' md id s r n m A B
 (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Δ u m B r)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (declared : declared_inductive Σ ind md id)
 (nonrecord : eta_record id = false)
 (typedL : typing Σ Γ t (tInd ind inst params))
 (typedR : typing Σ Δ u (tInd ind inst' params'))
 (common : typing Σ Γ u (tInd ind inst params))
 (sortedL : typing Σ Γ (tInd ind inst params) (tSort (subst_instance_sort inst id.(ind_sort))))
 (sortedR : typing Σ Δ (tInd ind inst' params') (tSort (subst_instance_sort inst' id.(ind_sort))))
 (positiveL : declarative_positive_type Σ Γ (tInd ind inst params))
 (positiveR : declarative_positive_type Σ Δ (tInd ind inst' params'))
 (nonproofL : Sort.is_sprop (subst_instance_sort inst id.(ind_sort)) = false)
 (nonproofR : Sort.is_sprop (subst_instance_sort inst' id.(ind_sort)) = false)
 evidence (bounded : csize left + csize right + 2 <= comparison_forest_size evidence.1)
 (earlier_heads : forall Ξ V (query : template_head_task (Σ := Σ) Ξ V),
   template_partial_evidence_lt
     (template_task_forest (task_head Ξ V query), template_task_syntax (task_head Ξ V query)) evidence ->
   forall S, typing Σ Ξ V S -> is_relevant typing Σ Ξ S ->
   graph body (split_local (request_whnf (trans_local Ξ) (trans V))) (Some (trans query.(head_task_end))))
 (earlier_neutrals : forall Ξ Ω x y residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω x y) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω x y) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans (tInd ind inst params)) (subst_instance_sort inst id.(ind_sort))
     (trans_local Δ) (trans (tInd ind inst' params')) (subst_instance_sort inst' id.(ind_sort))
     (trans t) (trans u)) (Some answer) /\
   (answer = true <-> ∥ convSpec0 typing Σ Γ  t u (tInd ind inst params) ∥).
Proof.
 destruct (template_split_retained_neutral_stop _ left) as [stopL sizeL].
 destruct (template_split_retained_neutral_stop _ right) as [stopR sizeR].
 pose (queryL := {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
   head_task_stop := C.dn_whnf_ne Σ Γ t stopL |}).
 pose (queryR := {| head_task_end := u; head_task_red := C.dn_red_refl Σ Δ u;
   head_task_stop := C.dn_whnf_ne Σ Δ u stopR |}).
 assert (lowerL : template_partial_evidence_lt
   (template_task_forest (task_head Γ t queryL), template_task_syntax (task_head Γ t queryL)) evidence).
 { left. cbn [fst]. rw template_task_forest_size.
   change (1 + S (csize stopL) < comparison_forest_size evidence.1). lia. }
 assert (lowerR : template_partial_evidence_lt
   (template_task_forest (task_head Δ u queryR), template_task_syntax (task_head Δ u queryR)) evidence).
 { left. cbn [fst]. rw template_task_forest_size.
   change (1 + S (csize stopR) < comparison_forest_size evidence.1). lia. }
 pose proof (runL := earlier_heads Γ t queryL lowerL _ typedL
   ltac:(exists (subst_instance_sort inst id.(ind_sort)); split; [exact sortedL|constructor;
     clear -nonproofL; destruct (subst_instance_sort inst id.(ind_sort)); first [reflexivity|discriminate nonproofL]])).
 pose proof (runR := earlier_heads Δ u queryR lowerR _ typedR
   ltac:(exists (subst_instance_sort inst' id.(ind_sort)); split; [exact sortedR|constructor;
     clear -nonproofR; destruct (subst_instance_sort inst' id.(ind_sort)); first [reflexivity|discriminate nonproofR]])).
 assert (selected : template_partial_represents (Σ := Σ) (partial_neutral_between Γ Δ t u)
   ([pack_comparison_certificate left;pack_comparison_certificate right],0)).
 { split; [|reflexivity]. exists n,m,A,B,s,r,left,right. reflexivity. }
 assert (lower : template_partial_evidence_lt
   ([pack_comparison_certificate left;pack_comparison_certificate right],0) evidence).
 { left. change (csize left + (csize right + 0) < comparison_forest_size evidence.1). lia. }
 destruct (earlier_neutrals Γ Δ t u _ selected lower contexts) as [answer [compared [positive negative]]].
 assert (common_stop : ∥ C.whne Σ Γ u ∥).
 { eapply (positive_neutral_context_conversion (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)).
   - exact (sq typedR).
   - exact (sq sortedR).
   - exact (sq stopR).
   - exact (sq positiveR).
   - exact nonproofR.
   - destruct contexts as [contexts]. apply sq.
     exact (EC.ctx_moves_sym contexts).
   - exact (sq (typing_wf_local typedL)). }
 exists answer. split.
 - eapply template_split_neutral_value_step.
   + now rw nonproofL.
   + destruct params; exact I.
   + destruct params'; exact I.
   + exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ declared nonrecord).
   + exact (template_split_nonrecord_inductive wfΣ translated _ _ _ _ _ declared nonrecord).
   + pose proof (template_certified_neutral_type_head_only Γ t stopL) as shape.
     pose proof (template_neutral_type_head_not_former _ shape) as not_former.
     destruct (trans t); exact I || contradiction.
   + pose proof (template_certified_neutral_type_head_only Δ u stopR) as shape.
     pose proof (template_neutral_type_head_not_former _ shape) as not_former.
     destruct (trans u); exact I || contradiction.
   + apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
   + apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
   + exact runL.
   + exact runR.
   + exact compared.
 - split.
   + intro yes. exact (positive yes _ _ typedL common).
   + intro converted. destruct answer; [reflexivity|]. exfalso. apply (negative eq_refl).
     exact (neutral_conversion_agreement (sq hComparison) positiveL (sq stopL) common_stop converted).
Qed.
End NeutralComparison.
End TemplateConversionTwoContextsCaseScrutinees.

(** * [TemplateConversionTwoContextsTelescopeArguments] *)
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICContextSubst.
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
Module TemplateConversionTwoContextsTelescopeArguments.
Arguments existT {A P}.
(** A declared telescope walk executes the same argument comparisons as
    its product type. Local definitions are substituted on each side. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICLiftSubst PCUICContextSubst PCUICCtxInst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsTelescopes TemplateConversionSplitNeutrals.TemplateConversionTwoContextsDeclaredArguments PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_whnf_let_inv Γ na b A t result
 (computed : graph body (split_local (request_whnf Γ (Ast.tLetIn na b A t))) result) :
 graph body (split_local (request_whnf Γ (Ast.subst0 [b] t))) result.
Proof.
 apply orec_graph_returns in computed. TemplateConversionSplitNeutrals.template_backend_unfold_in backend computed.
 exact (template_split_call_inv declarations universes
   (split_local (request_whnf Γ (Ast.subst0 [b] t))) result computed).
Qed.

Lemma template_split_arguments_heads_transport Γ Δ A B A' B' xs ys result
 (left : forall result, graph body (split_local (request_whnf Γ A)) result ->
   graph body (split_local (request_whnf Γ A')) result)
 (right : forall result, graph body (split_local (request_whnf Δ B)) result ->
   graph body (split_local (request_whnf Δ B')) result)
 (computed : exec (TemplateSplit.arguments Γ Δ A B xs ys) result) :
 exec (TemplateSplit.arguments Γ Δ A' B' xs ys) result.
Proof.
 destruct xs as [|x xs], ys as [|y ys]; try exact computed.
 cbn [TemplateSplit.arguments] in computed |- *.
 destruct (template_split_bind_inv declarations universes _ _ _ computed)
   as [[failed same]|[U [headL rest]]].
 - subst result. unfold TemplateSplit.bind. eapply orec_returns_bind.
   + apply template_backend_head, left.
     exact (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) None failed).
   + constructor.
 - eapply template_backend_bind.
   + apply template_backend_head, left.
     exact (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) _ headL).
   + destruct (template_split_bind_inv declarations universes _ _ _ rest)
       as [[failed same]|[V [headR tail]]].
     * subst result. unfold TemplateSplit.bind. eapply orec_returns_bind.
       -- apply template_backend_head, right.
          exact (template_split_call_inv declarations universes (split_local (request_whnf Δ B)) None failed).
       -- constructor.
     * eapply template_backend_bind; [|exact tail].
       apply template_backend_head, right.
       exact (template_split_call_inv declarations universes (split_local (request_whnf Δ B)) _ headR).
Qed.

Lemma template_split_known_head_inv {X} Γ A H (next : Ast.term -> TemplateSplit.action X) result
 (known : graph body (split_local (request_whnf Γ A)) (Some H))
 (computed : exec (TemplateSplit.bind (TemplateSplit.head Γ A) next) result) :
 exec (next H) result.
Proof.
 destruct (template_split_bind_inv declarations universes _ _ _ computed)
   as [[failed _]|[B [head rest]]].
 - pose proof (graph_functional body _ _ _
     (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) None failed) known).
   discriminate.
 - pose proof (graph_functional body _ _ _
     (template_split_call_inv declarations universes (split_local (request_whnf Γ A)) _ head) known) as same.
   injection same as ->. exact rest.
Qed.
End Graphs.

Definition template_split_telescope_shape (d e : context_decl) : Prop :=
 eq_binder_annot d.(decl_name) e.(decl_name) /\
 option_map (fun _ : term => tt) d.(decl_body) = option_map (fun _ : term => tt) e.(decl_body).

Section Telescopes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (Γ Δ : context).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Theorem template_split_telescope_from_arguments tel :
 forall tel' values values' args args' n m
 (left : C.deep_args Σ Γ args (subst_telescope values 0 tel) n)
 (right : C.deep_args Σ Δ args' (subst_telescope values' 0 tel') m) s T r U answer,
 Forall2 template_split_telescope_shape tel tel' ->
 exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (subst0 values (it_mkProd_or_LetIn (List.rev tel) s T)))
   (trans (subst0 values' (it_mkProd_or_LetIn (List.rev tel') r U)))
   (map trans args) (map trans args')) (Some answer) ->
 exec (TemplateSplit.telescope (trans_local Γ) (trans_local Δ)
   (map trans values) (map trans values') (trans_local tel) (trans_local tel')
   (map trans args) (map trans args')) (Some answer).
Proof.
 induction tel as [|[na [value|] A sd] tel ih];
   intros tel' values values' args args' n m left right s T r U answer shapes computed;
   destruct tel' as [|[nb [value'|] B rd] tel']; depelim shapes.
 all: try (destruct H as [names impossible]; discriminate impossible).
 - depelim left. depelim right. exact computed.
 - destruct H as [names bodies].
   change (na.(binder_relevance) = nb.(binder_relevance)) in names.
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true) by (rw names; apply ReflectEq.eqb_refl).
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values 0 _ tel) left)
     as [sourceL sizeL].
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values' 0 _ tel') right)
     as [sourceR sizeR].
   cbn [map_decl] in sourceL, sourceR. depelim sourceL. depelim sourceR.
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values value] values 0 tel)) sourceL) as [tailL tailSizeL].
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values' value'] values' 0 tel')) sourceR) as [tailR tailSizeR].
   rw !template_telescope_product_cons in computed.
   cbn [mkProd_or_LetIn subst0 subst trans] in computed.
   pose proof (continued := template_split_arguments_heads_transport declarations universes _ _ _ _ _ _ _ _ _
     (template_split_whnf_let_inv declarations universes _ _ _ _ _)
     (template_split_whnf_let_inv declarations universes _ _ _ _ _) computed).
   rw -(trans_subst _ [subst0 values value] 0) -(trans_subst _ [subst0 values' value'] 0) in continued.
   rw /subst1 -(subst_app_simpl [subst0 values value] values 0)
     -(subst_app_simpl [subst0 values' value'] values' 0) in continued.
   eapply template_backend_telescope_def; [exact namesb|reflexivity|reflexivity|].
   cbn [trans_decl TemplateBasicAst.decl_body].
   rw -(trans_subst value values 0) -(trans_subst value' values' 0).
   exact (ih tel' _ _ _ _ _ _ tailL tailR s T r U answer shapes continued).
 - destruct H as [names bodies].
   change (na.(binder_relevance) = nb.(binder_relevance)) in names.
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true) by (rw names; apply ReflectEq.eqb_refl).
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values 0 _ tel) left)
     as [sourceL sizeL].
   destruct (template_split_args_reindex _ _ _ _ _ (subst_telescope_cons values' 0 _ tel') right)
     as [sourceR sizeR].
   cbn [map_decl] in sourceL, sourceR. depelim sourceL. depelim sourceR.
   rw !template_telescope_product_cons in computed.
   cbn [mkProd_or_LetIn subst0 subst trans map TemplateSplit.arguments] in computed.
   pose proof (rest := template_split_known_head_inv declarations universes _ _ _ _ _
     (template_backend_whnf_product declarations universes _ _ _ _) computed).
   pose proof (worker := template_split_known_head_inv declarations universes _ _ _ _ _
     (template_backend_whnf_product declarations universes _ _ _ _) rest).
   rw namesb in worker. unfold TemplateSplit.and_then in worker.
   destruct (template_split_bind_inv declarations universes _ _ _ worker)
     as [[failed impossible]|[checked [comparison tail]]]; [discriminate impossible|].
   pose proof (compared := template_split_call_inv declarations universes
     (split_compare _ _ _ _ _ _ _ _) _ comparison).
   change (graph body (split_compare (trans_local Γ) (trans (subst0 values A))
     (template_relevance_sort na.(binder_relevance)) (trans_local Δ) (trans (subst0 values' B))
     (template_relevance_sort nb.(binder_relevance)) (trans a) (trans a0)) (Some checked)) in compared.
   rw !trans_subst in compared.
   eapply template_backend_telescope_assum; [exact namesb|reflexivity|reflexivity|exact compared|].
   destruct checked; [|exact tail].
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [a] values 0 tel)) sourceL3) as [tailL tailSizeL].
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [a0] values' 0 tel')) sourceR3) as [tailR tailSizeR].
   unfold TemplateSyntaxSharing.shared_subst1, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal in tail.
   rw -(trans_subst _ [a] 0) -(trans_subst _ [a0] 0) in tail.
   rw /subst1 -(subst_app_simpl [a] values 0) -(subst_app_simpl [a0] values' 0) in tail.
   exact (ih tel' _ _ _ _ _ _ tailL tailR s T r U answer shapes tail).
Qed.
End Telescopes.
End TemplateConversionTwoContextsTelescopeArguments.

(** * [TemplateConversionTwoContextsInductiveTypes] *)
Module TemplateConversionTwoContextsInductiveTypes.
Arguments existT {A P}.
(** Inductive type comparisons use the argument certificates retained by
    either a type normalization or a value normalization at a sort. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICAlphaAdmissible.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateSyntaxEquality TemplateConversionAgreements.TemplateConversionGlobalPositive TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsLocalModel TemplateConversionPartialProofs.TemplateConversionPartialSimulation TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsGlobalAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries TemplateConversionHeadRanks.TemplateConversionRank PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module EC := PCUICSafeConversionElChains.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_compare_inductive_types Γ Δ ind inst args ind' inst' args' answer
 (compared : graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer)) :
 graph body (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer).
Proof.
 destruct (template_partial_shortcut (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) eqn:shortcut.
 - pose proof (accepted := template_split_neutral_shortcut declarations universes
     (trans_local Γ) (trans_local Δ) _ _ shortcut).
   pose proof (graph_functional body (split_neutral (trans_local Γ) (trans_local Δ) _ _)
     _ _ compared accepted) as same.
   injection same as ->. apply template_backend_compare_shortcut. exact shortcut.
 - apply orec_returns_graph; try template_split_unfold backend.
   change (orec_returns body (TemplateSplit.compare_step declarations universes
     (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer)).
   unfold TemplateSplit.compare_step. rw shortcut. cbn [Sort.is_sprop Sort.super].
   cbn [trans]. rw template_native_disjoint_inductive.
   eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
   eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
   eapply template_backend_bind.
   { apply template_backend_head.
     exact (template_partial_simulate_ind declarations universes
       (model := template_split_local_model declarations universes) Γ ind inst args). }
   eapply template_backend_bind.
   { apply template_backend_head.
     exact (template_partial_simulate_ind declarations universes
       (model := template_split_local_model declarations universes) Δ ind' inst' args'). }
   destruct args, args'; apply template_backend_neutral; exact compared.
Qed.
(** A saturated inductive cannot be a sort or a product, even when its
    translated syntax is an application. *)
Definition template_split_sort_or_product (t : term) : bool :=
 match t with tSort _ | tProd _ _ _ _ _ => true | _ => false end.

Lemma template_split_compare_inductive_other Γ Δ ind inst args other (inductive_left : bool)
 (shape : template_split_sort_or_product other = true) :
 graph body (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (if inductive_left then tInd ind inst args else other))
   (trans (if inductive_left then other else tInd ind inst args))) (Some false).
Proof.
 pose proof (headΓ := template_partial_simulate_ind declarations universes
   (model := template_split_local_model declarations universes) Γ ind inst args).
 pose proof (headΔ := template_partial_simulate_ind declarations universes
   (model := template_split_local_model declarations universes) Δ ind inst args).
 destruct other; try discriminate shape; destruct inductive_left; destruct args as [|a args].
 all: apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 all: cbn [TemplateSplit.step TemplateSplit.compare_step template_partial_shortcut
   eqb_template_term template_surface_step trans Ast.mkApps Sort.is_sprop Sort.super].
 all: eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 all: eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 all: eapply template_backend_bind;
   [apply template_backend_head; first [apply template_backend_whnf_product|apply template_backend_whnf_sort|
     exact headΓ|exact headΔ]|].
 all: eapply template_backend_bind;
   [apply template_backend_head; first [apply template_backend_whnf_product|apply template_backend_whnf_sort|
     exact headΓ|exact headΔ]|].
 all: apply template_backend_neutral.
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend; constructor.
Qed.
End Graphs.

Section Conversion.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

Lemma template_split_inductive_conversion_iff Γ ind inst args ind' inst' args' md id s r
 (declared : declared_inductive Σ ind md id)
 (hv : ind_var ind md id = None)
 (left : typing Σ Γ (tInd ind inst args) (tSort s))
 (right : typing Σ Γ (tInd ind' inst' args') (tSort r)) :
 ∥ convSpec0 typing Σ Γ  (tInd ind inst args) (tInd ind' inst' args') (tSort s) ∥ <->
 template_global_head_agree Σ (Ast.tInd ind inst) (Ast.tInd ind' inst') /\
 ∥ conv_ctx_inst (fun Ξ a b A => convSpec0 typing Σ Ξ  a b A)
   Γ args args' (List.rev (ind_telescope md id inst)) ∥.
Proof.
 split.
 - intros [converted].
   destruct (type_ctor_inj_ind_left hInj Γ  ind inst args (tInd ind' inst' args') s r s
     (C.dn_whnf_ind Σ Γ ind inst args) (C.dn_whnf_ind Σ Γ ind' inst' args') left right converted)
     as [[inst0 [args0 [md0 [id0 [shape [declared0 [consistent [consistent' [instances walk]]]]]]]]]|
         [inst0 [args0 [md0 [id0 [v0 [declared0 [hv0 _]]]]]]]].
   + injection shape as family same_inst same_args. subst ind' inst0 args0.
     destruct (PCUICGlobalEnv.declared_inductive_inj
       (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [em ei].
     subst md0 id0.
     split; [|exact (sq walk)].
     split; [reflexivity|].
     exact (proj2 (template_masked_none wfΣ ind md id inst inst' declared hv) instances).
   + destruct (PCUICGlobalEnv.declared_inductive_inj
       (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [em ei].
     subst md0 id0. rw hv in hv0. discriminate hv0.
 - intros [[family instances] [walk]]. subst ind'.
   apply (template_masked_none wfΣ ind md id inst inst' declared hv) in instances.
   destruct (ind_node_data (sq wfΣ) declared (sq left)) as [[consistent _]].
   destruct (ind_node_data (sq wfΣ) declared (sq right)) as [[consistent' _]].
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   eapply conv_Ind; [exact (typing_wf_local left)|exact declared|exact consistent|exact consistent'|exact instances|exact walk].
Qed.
End Conversion.

Section InductiveTypes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.

Theorem template_split_type_inductives_agreement (parent : template_type_origin (Σ := Σ))
 ind inst args ind' inst' args'
 (left_shape : parent.(types_left).(problem_left) = tInd ind inst args)
 (right_shape : parent.(types_right).(problem_left) = tInd ind' inst' args')
 evidence (represented : template_partial_represents (partial_comparison (simulation_types parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t)))
     (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_value_agreement declarations child) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left].
 pose proof (template_type_origin_right parent) as [right].
 pose proof (template_type_origin_right_common wfΣ parent) as [common].
 rw left_shape in left. rw right_shape in right, common.
 destruct (inversion_tInd left) as [md [id [localL [declared [consistent typedArgs]]]]].
 destruct (inversion_tInd right) as [md' [id' [localR [declared' [consistent' typedArgs']]]]].
 destruct represented as [represented syntax].
 destruct represented as [certL [certR [forest [representedL representedR]]]].
 destruct (retained_inductive_arguments (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_left) ind inst args md id parent.(types_left_sort)
   left_shape parent.(types_left_shape) declared parent.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ parent.(types_left_shape))
   certL representedL) as [n [argsL smallerL]].
 destruct (retained_inductive_arguments (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_right) ind' inst' args' md' id' parent.(types_right_sort)
   right_shape parent.(types_right_shape) declared' parent.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ parent.(types_right_shape))
   certR representedR) as [m [argsR smallerR]].
 assert (bounded : certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
   comparison_forest_size evidence.1).
 { rw forest. unfold comparison_certificate_lt, comparison_certificate_size,
     pack_comparison_certificate in smallerL, smallerR.
   change (certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   unfold comparison_certificate_size. change (certified_derivation_size _ argsL < comparison_certificate_size certL) in smallerL.
   change (certified_derivation_size _ argsR < comparison_certificate_size certR) in smallerR.
   unfold comparison_certificate_size in smallerL, smallerR. lia. }
 unfold template_split_type_agreement. rw left_shape right_shape.
 destruct (ind_var ind md id) as [v|] eqn:hv.
 - destruct (template_split_movable_inductive_node_agreement wfΣ hInj hHeads hNorm hComparison
     declarations evidence earlier_heads earlier_types earlier translated
     parent.(types_left).(problem_context) parent.(types_right).(problem_context)
     parent.(types_contexts)
     ind inst args md id v n _ declared hv consistent left argsL
     ind' inst' args' md' id' m _ declared' consistent' right argsR bounded)
     as [answer [computed correct]].
   exists answer. split; [apply template_split_compare_inductive_types; exact computed|]. split.
   + intro yes. destruct (proj1 correct yes) as [[family masks] [goal]]. subst ind'.
     apply (template_masked_some wfΣ ind md id v inst inst' declared hv) in masks.
     apply sq.
     eapply (EC.ind_nodes_goal_chain wfΣ hNorm hInj hComparison declared hv left common); [|exact goal].
     apply PCUICNormalSound.masked_instance_eqb_cmp; [|exact masks].
     exact (PCUICIndMovable.declared_variance_length (wfΣ := wfΣ) _ _ _ _ _ declared
       (PCUICChainCollapse.ind_var_movable _ _ _ _ hv).2 consistent).
   + intros [chain]. apply (proj2 correct).
     assert (family : ind' = ind).
     { destruct (PCUICChainCollapse.chain_ind_collapse wfΣ hNorm hInj left chain) as [converted|nodes].
       - destruct (type_ctor_inj_ind_left hInj _ ind inst args (tInd ind' inst' args') _ _ _
           (C.dn_whnf_ind Σ _ ind inst args) (C.dn_whnf_ind Σ _ ind' inst' args') left common converted)
           as [[inst0 [args0 [md0 [id0 [shape _]]]]]|
               [inst0 [args0 [md0 [id0 [v0 [_ [_ [_ [_ [_ [_ [shape|[sb [s' shape]]]]]]]]]]]]]]].
         + now injection shape.
         + now injection shape.
         + discriminate shape.
       - destruct nodes as [i0 [u0 [u0' [a0 [a0' [md0 [id0 [v0 [eX [eY _]]]]]]]]]].
         injection eX as -> _ _. now injection eY. }
     subst ind'.
     destruct (EC.ind_nodes_goal wfΣ hNorm hInj declared hv left common chain) as [cmp goal].
     split; [|exact (sq goal)].
     split; [reflexivity|].
     apply (template_masked_some wfΣ ind md id v inst inst' declared hv).
     exact (PCUICNormalComparisonSteps.masked_instance_cmp_eqb _ _ _ cmp).
 - destruct (template_split_inductive_node_agreement wfΣ hInj hNorm translated
     parent.(types_left).(problem_context) parent.(types_right).(problem_context)
     parent.(types_contexts) evidence earlier
     ind inst args md id n _ declared hv consistent left argsL
     ind' inst' args' md' id' m _ declared' consistent' right argsR bounded)
     as [answer [computed correct]].
   pose proof (parts := template_split_inductive_conversion_iff wfΣ hInj _ _ _ _ _ _ _ _ _ _ _ declared hv left common).
   exists answer. split; [apply template_split_compare_inductive_types; exact computed|]. split.
   + intro yes. destruct (proj2 parts (proj1 correct yes)) as [converted]. apply sq.
     exact (PCUICConversionChain.chain_cons (_; converted) (PCUICConversionChain.chain_nil _ _ _)).
   + intros [chain]. apply (proj2 correct), (proj1 parts).
     destruct (PCUICChainCollapse.chain_ind_collapse wfΣ hNorm hInj left chain) as [converted|nodes];
       [exact (sq converted)|].
     exfalso.
     destruct nodes as [i0 [u0 [u0' [a0 [a0' [md0 [id0 [v0 [eX [eY [declared0 [hv0 _]]]]]]]]]]]].
     injection eX as <- _ _.
     destruct (PCUICGlobalEnv.declared_inductive_inj
       (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (PCUICTyping.declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [em ei].
     subst md0 id0. rw hv in hv0. discriminate hv0.
Qed.
End InductiveTypes.

Section InductiveMismatch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.

Theorem template_split_type_inductive_other_agreement (parent : template_type_origin (Σ := Σ))
 ind inst args other (inductive_left : bool)
 (other_shape : template_split_sort_or_product other = true)
 (left_shape : parent.(types_left).(problem_left) =
   if inductive_left then tInd ind inst args else other)
 (right_shape : parent.(types_right).(problem_left) =
   if inductive_left then other else tInd ind inst args) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left_typed].
 pose proof (template_type_origin_right_common wfΣ parent) as [right_typed].
 rw left_shape in left_typed. rw right_shape in right_typed.
 assert (refute : forall s0, typing Σ parent.(types_left).(problem_context) (tInd ind inst args) (tSort s0) ->
   PCUICConversionChain.Chain Σ parent.(types_left).(problem_context) (tInd ind inst args) other -> False).
 { intros s0 typed chain. destruct other; try discriminate other_shape.
   - pose proof (PCUICChainCollapse.chain_core_collapse wfΣ hNorm hInj typed
       ltac:(apply C.dn_whnf_ind) ltac:(apply C.dn_whnf_sort) eq_refl eq_refl eq_refl chain) as [converted|nodes];
       [|destruct nodes as [i0 [u0 [u0' [a0 [a0' [md0 [id0 [v0 [eX [eY _]]]]]]]]]]; discriminate eY].
     pose proof (sorted := (conv_typing wfΣ _  _ _ _ converted).2).
     destruct (type_ctor_inj_ind_left hInj _  ind inst args _ _ _ _
       (C.dn_whnf_ind Σ _ _ _ _) ltac:(apply C.dn_whnf_sort) typed sorted converted)
       as [[inst0 [args0 [md [id [same _]]]]]|
           [inst0 [args0 [md [id [v0 [_ [_ [_ [_ [_ [_ [same|[sb [s' same]]]]]]]]]]]]]]];
       discriminate same.
   - exact (PCUICChainCollapse.chain_ind_prod_absurd wfΣ hNorm hInj typed chain). }
 unfold template_split_type_agreement. rw left_shape right_shape.
 exists false. split; [apply template_split_compare_inductive_other; exact other_shape|].
 split; [discriminate|]. intros [chain]. exfalso.
 destruct inductive_left.
 - exact (refute _ left_typed chain).
 - exact (refute _ right_typed (PCUICConversionChain.chain_sym chain)).
Qed.
End InductiveMismatch.
End TemplateConversionTwoContextsInductiveTypes.

(** * [TemplateConversionTwoContextsTypeValues] *)
Module TemplateConversionTwoContextsTypeValues.
Arguments existT {A P}.
(** Type-valued requests reuse exposed type comparison with their original
    certificates. Changing the assigned sorts does not change the decision. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsInductiveTypes TemplateConversionHeadRanks.TemplateConversionRank PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Sorts.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_head_sort_result Γ s result
 (computed : exec (TemplateSplit.head Γ (Ast.tSort s)) result) :
 result = Some (Ast.tSort s).
Proof.
 pose proof (called := template_split_call_inv declarations universes
   (split_local (request_whnf Γ (Ast.tSort s))) result computed).
 exact (graph_functional body _ _ _ called
   (template_backend_whnf_sort declarations universes Γ s)).
Qed.

Lemma template_split_compare_assigned_sorts Γ S s Δ R r t u result S' R'
 (computed : graph body (split_compare Γ (Ast.tSort S) s Δ (Ast.tSort R) r t u) result) :
 graph body (split_compare Γ (Ast.tSort S') s Δ (Ast.tSort R') r t u) result.
Proof.
 apply orec_graph_returns in computed. TemplateConversionSplitNeutrals.template_backend_unfold_in backend computed.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort S) s
   Δ (Ast.tSort R) r t u) result) in computed.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort S') s
   Δ (Ast.tSort R') r t u) result).
 unfold TemplateSplit.compare_step in computed |- *.
 destruct (template_partial_shortcut t u); [exact computed|].
 destruct (Sort.is_sprop s && Sort.is_sprop r); [exact computed|].
 destruct (template_native_disjoint t u) in computed |- *; [exact computed|].
 destruct (template_split_bind_inv declarations universes _ _ _ computed)
   as [[failed _]|[left [left_run rest]]].
 - discriminate (template_split_head_sort_result Γ S None failed).
 - pose proof (same := template_split_head_sort_result Γ S _ left_run). injection same as ->.
   eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
   destruct (template_split_bind_inv declarations universes _ _ _ rest)
     as [[failed _]|[right [right_run tail]]].
   + discriminate (template_split_head_sort_result Δ R None failed).
   + pose proof (same := template_split_head_sort_result Δ R _ right_run). injection same as ->.
     eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
     exact tail.
Qed.
End Sorts.

(** All pairings of the three exposed type constructors, including their
    no-confusion cases. *)
Definition template_split_exposed_type_heads (t u : term) : bool :=
 match t, u with
 | tSort _, tSort _ | tProd _ _ _ _ _, tProd _ _ _ _ _
 | tSort _, tProd _ _ _ _ _ | tProd _ _ _ _ _, tSort _
 | tInd _ _ _, tInd _ _ _
 | tInd _ _ _, tSort _ | tSort _, tInd _ _ _
 | tInd _ _ _, tProd _ _ _ _ _ | tProd _ _ _ _ _, tInd _ _ _ => true
 | _, _ => false
 end.

Section ExposedTypes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.

Theorem template_split_exposed_types_agreement (parent : template_type_origin (Σ := Σ))
 (heads : template_split_exposed_type_heads parent.(types_left).(problem_left)
   parent.(types_right).(problem_left) = true)
 evidence (represented : template_partial_represents (partial_comparison (simulation_types parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t)))
     (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child)
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_value_agreement declarations child) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 destruct (template_split_type_heads parent.(types_left).(problem_left)
   parent.(types_right).(problem_left)) eqn:simple.
 - apply (template_split_type_heads_agreement wfΣ hInj hHeads hNorm hComparison declarations parent simple).
   + apply sq. exists evidence.1. exact (proj1 represented).
   + intros child lower.
     destruct (template_partial_comparison_lower _ _ lower) as [_ select].
     destruct (select evidence represented) as [residual [selected smaller]].
     exact (earlier_types child residual selected smaller).
 - unfold template_split_exposed_type_heads in heads.
   destruct parent.(types_left).(problem_left) eqn:left_shape; try discriminate heads;
     destruct parent.(types_right).(problem_left) eqn:right_shape; try discriminate heads; try discriminate simple.
   all: try solve [eapply (template_split_type_inductive_other_agreement
     wfΣ hInj hHeads hNorm hComparison declarations parent _ _ _ _ false);
     [|exact left_shape|exact right_shape]; reflexivity].
   all: try solve [eapply (template_split_type_inductive_other_agreement
     wfΣ hInj hHeads hNorm hComparison declarations parent _ _ _ _ true);
     [|exact left_shape|exact right_shape]; reflexivity].
   exact (template_split_type_inductives_agreement wfΣ hInj hHeads hNorm hComparison translated
     parent _ _ _ _ _ _ left_shape right_shape evidence represented earlier_heads earlier_types earlier_values).
Qed.
End ExposedTypes.

Section TypeValues.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Definition template_split_value_type_origin (parent : origin_view_problem (Σ := Σ)) S R
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort R) : template_type_origin :=
 {| types_left := parent.(origin_request);
    types_right := origin_problem parent.(request_origin);
    types_left_sort := S; types_right_sort := R;
    types_left_kind := value; types_right_kind := value;
    types_left_shape := shape; types_right_shape := own_shape;
    types_contexts := parent.(request_origin).(origin_contexts) |}.

Context (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context {source_reader : template_split_source_reader Σ declarations (template_universes Σ) backend}.
Local Abbreviation universes := (template_universes Σ).

Lemma template_split_sorted_value_from_types (parent : origin_view_problem (Σ := Σ)) S R
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort R)
 (computed : template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations
   (template_split_value_type_origin parent S R value shape own_shape)) :
 template_split_value_agreement declarations parent.
Proof.
 pose (types := template_split_value_type_origin parent S R value shape own_shape).
 change (template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations types) in computed.
 pose proof (left_flag := template_sorted_problem_nonproof wfΣ hInj hNorm _ _ shape).
 pose proof (right_flag := template_sorted_problem_nonproof wfΣ hInj hNorm
   (origin_problem parent.(request_origin)) _ own_shape).
 destruct computed as [answer [graph_computed verdict]].
 exists answer. split.
 - pose proof (at_sorts := template_split_compare_assigned_sorts declarations universes
     _ _ _ _ _ _ _ _ _ S R graph_computed).
   unfold template_split_value_type_origin, types in at_sorts.
   cbn [types_left types_right problem_left problem_context] in at_sorts.
   rw shape own_shape. cbn [trans].
   eapply template_split_compare_relevance; [| |exact at_sorts].
   + cbn [Sort.super Sort.is_sprop]. symmetry. exact left_flag.
   + cbn [Sort.super Sort.is_sprop]. symmetry. exact right_flag.
 - rw verdict.
   pose proof parent.(origin_request).(problem_left_typed) as [typedL].
   pose proof parent.(origin_request).(problem_right_typed) as [typedR].
   rw shape in typedL typedR. rw shape.
   change (∥ PCUICConversionChain.Chain Σ parent.(origin_request).(problem_context)
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) ∥ <->
     ∥ convSpec0 typing Σ parent.(origin_request).(problem_context)
       parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) (tSort S) ∥).
   split; intros [x]; apply sq.
   + refine (PCUICNormalComparisonInduction.chain_conversion_at_sort wfΣ hNorm hInj hComparison
       x typedL typedR _).
     apply normal_sort_eqb_spec. destruct S; reflexivity.
   + exact (PCUICConversionChain.chain_cons (_; x) (PCUICConversionChain.chain_nil _ _ _)).
Qed.

End TypeValues.
End TemplateConversionTwoContextsTypeValues.

(** * [TemplateConversionTwoContextsMixedTypes] *)
From MetaRocq.PCUIC Require PCUICAstUtils.
From MetaRocq.SafeChecker Require PCUICSafeConversionAttemptProperties.
Module TemplateConversionTwoContextsMixedTypes.
Arguments existT {A P}.
(** Sorted canonical heads and neutral types cannot be convertible. The
    operational proof retains both original weak-head queries. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsTypeValues TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionSimulations.TemplateConversionSpine TemplateSyntaxEquality TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress PCUICSafeConversionAttemptProperties PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_canonical_type (t : term) : bool :=
 match t with tSort _ | tProd _ _ _ _ _ | tInd _ _ _ => true | _ => false end.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_compare_different_type_heads Γ Δ t u
 (shortcut : template_partial_shortcut t u = false)
 (different : match t,u with
   | Ast.tSort _,Ast.tSort _ | Ast.tProd _ _ _,Ast.tProd _ _ _ => False | _,_ => True end)
 (runL : graph body (split_local (request_whnf Γ t)) (Some t))
 (runR : graph body (split_local (request_whnf Δ u)) (Some u))
 (compared : graph body (split_neutral Γ Δ t u) (Some false)) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) (Some false).
Proof.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (orec_returns body (TemplateSplit.compare_step declarations universes Γ
   (Ast.tSort Sort.type0) (Sort.super Sort.type0) Δ
   (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) (Some false)).
 unfold TemplateSplit.compare_step. rw shortcut (template_native_disjoint_stopped declarations universes Γ t u runL).
 cbn [Sort.is_sprop Sort.super].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head; exact runL|].
 eapply template_backend_bind; [apply template_backend_head; exact runR|].
 destruct t; destruct u; try contradiction different; apply template_backend_neutral; exact compared.
Qed.


Lemma template_split_mixed_type_graph Γ Δ former other (former_left : bool)
 (canonical : template_split_canonical_type former = true)
 (neutral : template_source_neutral_type_head other)
 (runL : graph body (split_local (request_whnf (trans_local Γ)
   (trans (if former_left then former else other))))
   (Some (trans (if former_left then former else other))))
 (runR : graph body (split_local (request_whnf (trans_local Δ)
   (trans (if former_left then other else former))))
   (Some (trans (if former_left then other else former)))) :
 graph body (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (if former_left then former else other)) (trans (if former_left then other else former))) (Some false).
Proof.
 unfold template_source_neutral_type_head, head in neutral.
 destruct (decompose_app other) as [h args] eqn:spine.
 pose proof (decompose_app_inv spine) as source. subst other.
 destruct former_left; cbn beta iota in runL, runR |- *.
 all: rw trans_mkApps in runL, runR |- *.
 all: destruct h; try contradiction neutral.
 all: destruct former; try discriminate canonical.
 all: destruct args as [|arg args].
 all: repeat match goal with
 | |- context [trans (tInd _ _ ?params)] => is_var params; destruct params as [|param params]
 end.
 all: apply template_split_compare_different_type_heads;
   [reflexivity|exact I|exact runL|exact runR|].
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend.
 all: cbn [TemplateSplit.step TemplateSplit.neutral_step template_partial_shortcut
   eqb_template_term template_surface_step trans Ast.mkApps map].
 all: try constructor.
 all: apply template_backend_and_false, template_backend_neutral.
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend; constructor.
Qed.
End Graphs.

Lemma template_certified_source_neutral_head {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t
 (neutral : C.whne Σ Γ t) : template_source_neutral_type_head t.
Proof.
 change (match C.nj_whne Γ t with
   | C.nj_whne _ t => template_source_neutral_type_head t | _ => True end).
 induction neutral; cbn; try exact I.
 - change (template_source_neutral_type_head (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_source_neutral_type_head in *. now rw head_mkApps.
 - unfold template_source_neutral_type_head. now rw head_mkApps.
 - unfold template_source_neutral_type_head. now rw head_mkApps.
 - unfold template_source_neutral_type_head. now rw head_mkApps.
Qed.

Lemma template_split_canonical_type_former t (canonical : template_split_canonical_type t = true) :
 value_former t = true.
Proof. destruct t; try discriminate canonical; reflexivity. Qed.

Lemma template_split_neutral_not_canonical {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t
 (neutral : C.whne Σ Γ t) : template_split_canonical_type t = false.
Proof.
 pose proof (whne_not_value_former _ _ neutral) as not_former.
 destruct t; reflexivity || discriminate not_former.
Qed.

Lemma template_split_type_ctor_canonical_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t u
 (agreement : deep_type_ctor_agree Σ Γ  t u) (neutral : C.whne Σ Γ t) :
 template_split_canonical_type u = false.
Proof.
 pose proof (template_split_neutral_not_canonical _ _ neutral) as not_canonical.
 destruct agreement; try reflexivity; try discriminate not_canonical.
 - exact (template_split_neutral_not_canonical _ _ w0).
 - destruct l; try reflexivity; try discriminate not_canonical.
   all: exfalso; exact (PCUICNormalSound.certified_whne_not_up _ _ _ _ _ neutral).
Qed.

Record template_split_mixed_type_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (p : template_type_origin (Σ := Σ)) : Type := {
 split_mixed_former_left : bool;
 split_mixed_canonical : template_split_canonical_type
   (if split_mixed_former_left then p.(types_left).(problem_left) else p.(types_right).(problem_left)) = true;
 split_mixed_neutral : ∥ C.whne Σ
   (if split_mixed_former_left then p.(types_right).(problem_context) else p.(types_left).(problem_context))
   (if split_mixed_former_left then p.(types_right).(problem_left) else p.(types_left).(problem_left)) ∥
}.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.

(** A neutral type and a canonical type former are never related by a chain:
    the chain collapses to a conversion of their cores, which are themselves. *)
Lemma template_split_mixed_chain_absurd Γ X Y s0
 (typedY : typing Σ Γ Y (tSort s0)) (canonical : template_split_canonical_type X = true)
 (neutral : C.whne Σ Γ Y) (headX : C.whnf Σ Γ X)
 (chain : PCUICConversionChain.Chain Σ Γ Y X) : False.
Proof.
 pose proof (C.dn_whnf_ne Σ _ _ neutral) as headY.
 assert (coreX : PCUICChainCollapse.lift_core X = X) by (destruct X; try discriminate canonical; reflexivity).
 pose proof (PCUICChainCollapse.chain_core_collapse wfΣ hNorm hInj typedY headY headX
   ltac:(eapply PCUICChainCollapse.whne_not_prod; eassumption)
   ltac:(eapply PCUICChainCollapse.whne_core; eassumption) coreX chain) as [converted|nodes].
 2: { destruct nodes as [i0 [u0 [u0' [a0 [a0' [md0 [id0 [v0 [eY [eX _]]]]]]]]]]. subst Y. pose proof (template_split_neutral_not_canonical _ _ neutral) as nc. discriminate nc. }
 pose proof (typedX := (conv_typing wfΣ _  _ _ _ converted).2).
 pose proof (hInj _ _ _ _ _ _ headY headX typedY typedX converted) as agrees.
 pose proof (template_split_type_ctor_canonical_agreement _ _ _ agrees neutral) as same.
 rw canonical in same. discriminate same.
Qed.

Theorem template_split_mixed_types_agreement (p : template_type_origin (Σ := Σ))
 (frame : template_split_mixed_type_frame p) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p.
Proof.
 destruct frame as [former_left canonical neutral].
 assert (heads : ∥ C.whnf Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ∥ /\
   ∥ C.whnf Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ∥).
 { destruct former_left; destruct neutral as [neutral]; split.
   - exact (whnf_of_value_former _ _ (template_split_canonical_type_former _ canonical)).
   - exact (sq (C.dn_whnf_ne Σ _ _ neutral)).
   - exact (sq (C.dn_whnf_ne Σ _ _ neutral)).
   - exact (whnf_of_value_former _ _ (template_split_canonical_type_former _ canonical)). }
 destruct heads as [headL headR].
 assert (different : template_split_canonical_type p.(types_left).(problem_left) <>
   template_split_canonical_type p.(types_right).(problem_left)).
 { destruct former_left; destruct neutral as [neutral];
     rw canonical (template_split_neutral_not_canonical _ _ neutral); discriminate. }
 pose proof (template_type_origin_left p) as [typedL].
 pose proof (template_type_origin_right p) as [typedR].
 pose proof (template_type_origin_right_common wfΣ p) as [typedCommon].
 assert (common_head : ∥ C.whnf Σ p.(types_left).(problem_context) p.(types_right).(problem_left) ∥).
 { eapply (positive_whnf_context_conversion (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)).
   - exact (sq typedR).
   - exact (sq (type_Sort Σ _ _ (typing_wf_local typedR) (typing_wf_sort wfΣ typedR))).
   - exact headR.
   - apply sq. constructor.
   - destruct p.(types_right_sort); reflexivity.
   - destruct p.(types_contexts) as [contexts]. apply sq.
     exact (EC.ctx_moves_sym contexts).
   - exact (sq (typing_wf_local typedL)). }
 assert (refutes : ∥ PCUICConversionChain.Chain Σ p.(types_left).(problem_context)
   p.(types_left).(problem_left) p.(types_right).(problem_left) ∥ -> False).
 { intros [chain]. destruct headL as [headL], common_head as [common_head].
   destruct former_left; destruct neutral as [neutral].
   - { assert (moved : ∥ C.whne Σ p.(types_left).(problem_context) p.(types_right).(problem_left) ∥).
       { eapply (positive_neutral_context_conversion (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)).
         - exact (sq typedR).
         - exact (sq (type_Sort Σ _ _ (typing_wf_local typedR) (typing_wf_sort wfΣ typedR))).
         - exact (sq neutral).
         - apply sq. constructor.
         - destruct p.(types_right_sort); reflexivity.
         - destruct p.(types_contexts) as [contexts]. apply sq. exact (EC.ctx_moves_sym contexts).
         - exact (sq (typing_wf_local typedL)). }
       destruct moved as [neutralC].
     exact (template_split_mixed_chain_absurd _ _ _ _ typedCommon canonical neutralC headL
       (PCUICConversionChain.chain_sym chain)). }
   - exact (template_split_mixed_chain_absurd _ _ _ _ typedL canonical neutral common_head chain). }
 destruct represented as [[left [right [forest [left_rep right_rep]]]] syntax].
 assert (boundL : comparison_certificate_size left <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size left <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 assert (boundR : comparison_certificate_size right <= comparison_forest_size evidence.1).
 { rw forest. change (comparison_certificate_size right <= comparison_certificate_size left +
     (comparison_certificate_size right + 0)). lia. }
 pose proof (runL := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_left) left evidence p.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape)) left_rep boundL headL earlier_heads).
 pose proof (runR := template_split_retained_stopped_head wfΣ hInj hNorm declarations
   p.(types_right) right evidence p.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape)) right_rep boundR headR earlier_heads).
 unfold template_split_type_agreement. exists false.
 split; [|split; [discriminate|intro chain; exfalso; exact (refutes chain)]].
 destruct former_left; destruct neutral as [neutral].
 - apply (template_split_mixed_type_graph declarations (template_universes Σ) _ _
     p.(types_left).(problem_left) p.(types_right).(problem_left) true canonical); try assumption.
   change (template_source_neutral_type_head p.(types_right).(problem_left)).
   exact (template_certified_source_neutral_head _ _ neutral).
 - apply (template_split_mixed_type_graph declarations (template_universes Σ) _ _
     p.(types_right).(problem_left) p.(types_left).(problem_left) false canonical); try assumption.
   exact (template_certified_source_neutral_head _ _ neutral).
Qed.
End Agreement.

Definition template_split_mixed_type_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ)) :
 option (template_split_mixed_type_frame p).
Proof.
 destruct (Bool.bool_dec (template_split_canonical_type p.(types_left).(problem_left)) true)
   as [canonical|not_canonical].
 - destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ p.(types_right).(problem_left_typed)) as [neutral|]; [|exact None].
   exact (Some {| split_mixed_former_left := true; split_mixed_canonical := canonical;
     split_mixed_neutral := neutral |}).
 - destruct (Bool.bool_dec (template_split_canonical_type p.(types_right).(problem_left)) true)
     as [right_canonical|not_right_canonical]; [|exact None].
   destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed)) as [neutral|]; [|exact None].
   exact (Some {| split_mixed_former_left := false; split_mixed_canonical := right_canonical;
     split_mixed_neutral := neutral |}).
Defined.

Lemma template_split_guarded_neutral_total {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) Γ t T
 (typed : ∥ typing Σ Γ t T ∥) (neutral : C.whne Σ Γ t) :
 guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) t typed <> None.
Proof.
 unfold guarded_neutral_head_typed.
 eapply (guarded_neutral_head_total (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)); [|exact neutral].
 unfold neutral_guard_queries_total. intros. discriminate.
Qed.

Lemma template_split_mixed_type_view_total {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ))
 (frame : template_split_mixed_type_frame p) :
 template_split_mixed_type_view wfΣ hInj hHeads hNorm hComparison p <> None.
Proof.
 destruct frame as [former_left canonical neutral].
 destruct former_left; destruct neutral as [neutral].
 - unfold template_split_mixed_type_view.
   destruct (Bool.bool_dec (template_split_canonical_type p.(types_left).(problem_left)) true)
     as [read_canonical|impossible]; [|contradiction].
   destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ p.(types_right).(problem_left_typed)) eqn:read; [discriminate|].
   exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hHeads hNorm hComparison _ _ _
     p.(types_right).(problem_left_typed) neutral read).
 - unfold template_split_mixed_type_view.
   destruct (Bool.bool_dec (template_split_canonical_type p.(types_left).(problem_left)) true)
     as [impossible|read_neutral].
   { pose proof impossible as wrong. rw (template_split_neutral_not_canonical _ _ neutral) in wrong. discriminate. }
   destruct (Bool.bool_dec (template_split_canonical_type p.(types_right).(problem_left)) true)
     as [read_canonical|impossible]; [|contradiction].
   destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed)) eqn:read; [discriminate|].
   exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hHeads hNorm hComparison _ _ _
     p.(types_left).(problem_left_typed) neutral read).
Qed.

(** Logical normalization is used only to classify a stopped, well-typed
    type. It does not supply a new certificate to the recursive order. *)
Lemma template_split_stopped_type_shape {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) Γ t S
 (typed : typing Σ Γ t (tSort S)) (stopped : C.whnf Σ Γ t) :
 template_split_canonical_type t = true \/ ∥ C.whne Σ Γ t ∥ \/
   exists s s' X, t = tUp s s' X.
Proof.
 pose proof (type_Sort Σ _ _ (typing_wf_local typed) (typing_wf_sort wfΣ typed)) as sorted.
 destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typed sorted) as [nS [n normal]].
 pose proof (deep_normal_sort_type wfΣ normal) as type_normal.
 destruct (retained_type_head (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) Γ t t S n type_normal
   (sq (C.dn_red_refl Σ Γ t)) (sq stopped)) as [endpoint smaller].
 unfold C.deep_type_whnf in endpoint. depelim endpoint; try (left; reflexivity).
 all: first [right; left; now apply sq | right; right; do 3 eexists; reflexivity].
Qed.

Lemma template_split_neutral_type_view_total {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ))
 (left : C.whne Σ p.(types_left).(problem_context) p.(types_left).(problem_left))
 (right : C.whne Σ p.(types_right).(problem_context) p.(types_right).(problem_left)) :
 template_split_neutral_type_view wfΣ hInj hHeads hNorm hComparison p <> None.
Proof.
 unfold template_split_neutral_type_view.
 change (match guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed) with
   | Some l => match guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
       _ p.(types_right).(problem_left_typed) with Some r => Some (l, r) | None => None end
   | None => None end <> None).
 destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ p.(types_left).(problem_left_typed)) eqn:readL.
 - destruct (guarded_neutral_head_typed (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
     _ p.(types_right).(problem_left_typed)) eqn:readR; [discriminate|].
   exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hHeads hNorm hComparison _ _ _
     p.(types_right).(problem_left_typed) right readR).
 - exfalso. exact (template_split_guarded_neutral_total wfΣ hInj hHeads hNorm hComparison _ _ _
     p.(types_left).(problem_left_typed) left readL).
Qed.

(** The three existing type dispatches exhaust well-typed weak-head forms.
    A residual type comparison therefore requires a genuine head reduction. *)
Theorem template_split_stopped_types_covered {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ))
 (left : C.whnf Σ p.(types_left).(problem_context) p.(types_left).(problem_left))
 (right : C.whnf Σ p.(types_right).(problem_context) p.(types_right).(problem_left)) :
 (exists s s' X, p.(types_left).(problem_left) = tUp s s' X) \/
 (exists s s' X, p.(types_right).(problem_left) = tUp s s' X) \/
 template_split_exposed_type_heads p.(types_left).(problem_left) p.(types_right).(problem_left) = true \/
 template_split_neutral_type_view wfΣ hInj hHeads hNorm hComparison p <> None \/
 template_split_mixed_type_view wfΣ hInj hHeads hNorm hComparison p <> None.
Proof.
 destruct (template_type_origin_left p) as [typedL].
 destruct (template_type_origin_right p) as [typedR].
 destruct (template_split_stopped_type_shape wfΣ hInj hHeads hNorm hComparison _ _ _ typedL left)
   as [canonicalL|[[neutralL]|liftedL]]; [| |left; exact liftedL].
 all: destruct (template_split_stopped_type_shape wfΣ hInj hHeads hNorm hComparison _ _ _ typedR right)
   as [canonicalR|[[neutralR]|liftedR]]; [| |right; left; exact liftedR]; right; right.
 - left. destruct p.(types_left).(problem_left); try discriminate canonicalL;
     destruct p.(types_right).(problem_left); try discriminate canonicalR; reflexivity.
 - right; right. apply template_split_mixed_type_view_total.
   exact {| split_mixed_former_left := true; split_mixed_canonical := canonicalL;
     split_mixed_neutral := sq neutralR |}.
 - right; right. apply template_split_mixed_type_view_total.
   exact {| split_mixed_former_left := false; split_mixed_canonical := canonicalR;
     split_mixed_neutral := sq neutralL |}.
 - right; left. now apply template_split_neutral_type_view_total.
Qed.
(** ** Stuck lifted types

    A stuck lift [tUp s s' X] is erased by the translation, so the Template
    worker compares [X] itself. The simulation peels the lift of one side and
    keeps the other side's request, and [Chain] absorbs the lift both ways. *)
Section LiftedTypes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.

Lemma template_simulation_left_lower (child parent : template_simulation_request (Σ := Σ))
 (supported : template_simulation_supported parent)
 (left : view_problem_retained_lt (simulation_left child) (simulation_left parent))
 (right : simulation_right child = simulation_right parent) :
 template_simulation_lt child parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct left as [_ left]. destruct (left l hl) as [l' [hl' smaller]].
 exists [l'; r]. split; [exists l', r; repeat split; [assumption|rewrite right; assumption]|].
 unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Lemma template_simulation_right_lower (child parent : template_simulation_request (Σ := Σ))
 (supported : template_simulation_supported parent)
 (left : simulation_left child = simulation_left parent)
 (right : view_problem_retained_lt (simulation_right child) (simulation_right parent)) :
 template_simulation_lt child parent.
Proof.
 split; [exact supported|]. intros certificates [l [r [-> [hl hr]]]].
 destruct right as [_ right]. destruct (right r hr) as [r' [hr' smaller]].
 exists [l; r']. split; [exists l, r'; repeat split; [rewrite left; assumption|assumption]|].
 unfold comparison_forest_lt, comparison_certificate_lt in *. cbn [comparison_forest_size]. lia.
Qed.

Definition template_type_lift_left (parent : template_type_origin (Σ := Σ)) X s
 (typed : ∥ typing Σ parent.(types_left).(problem_context) X (tSort s) ∥) : template_type_origin (Σ := Σ) :=
 {| types_left := template_type_self wfΣ _ X s typed;
    types_right := parent.(types_right);
    types_left_sort := s; types_right_sort := parent.(types_right_sort);
    types_left_kind := eq_refl; types_right_kind := parent.(types_right_kind);
    types_left_shape := eq_refl; types_right_shape := parent.(types_right_shape);
    types_contexts := parent.(types_contexts) |}.

Definition template_type_lift_right (parent : template_type_origin (Σ := Σ)) Y s
 (typed : ∥ typing Σ parent.(types_right).(problem_context) Y (tSort s) ∥) : template_type_origin (Σ := Σ) :=
 {| types_left := parent.(types_left);
    types_right := template_type_self wfΣ _ Y s typed;
    types_left_sort := parent.(types_left_sort); types_right_sort := s;
    types_left_kind := parent.(types_left_kind); types_right_kind := eq_refl;
    types_left_shape := parent.(types_left_shape); types_right_shape := eq_refl;
    types_contexts := parent.(types_contexts) |}.

Theorem template_split_type_lift_left_agreement (parent : template_type_origin (Σ := Σ)) s s' X
 (left_shape : parent.(types_left).(problem_left) = tUp s s' X)
 (head : ∥ C.whnf Σ parent.(types_left).(problem_context) parent.(types_left).(problem_left) ∥)
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child, template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left_typed]. rw left_shape in left_typed.
 destruct (PCUICConversionBoundary.inversion_tUp left_typed) as [inner [ws' leq]].
 pose (child := template_type_lift_left parent X s (sq inner)).
 assert (lower : template_simulation_lt (simulation_types child) (simulation_types parent)).
 { apply template_simulation_left_lower; [exact supported| |reflexivity].
   assert (left_supported : view_problem_supported parent.(types_left)).
   { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (@existT _ _ l hl)). }
   exact (retained_lift_core_lower (sq wfΣ) (sq hInj) (sq hNorm) parent.(types_left) s s' X
     parent.(types_left_sort) parent.(types_left_kind) parent.(types_left_shape)
     (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ parent.(types_left_shape))
     head left_shape left_supported (template_type_self wfΣ _ X s (sq inner))
     eq_refl eq_refl eq_refl eq_refl). }
 destruct (earlier child lower) as [answer [computed verdict]].
 unfold template_split_type_agreement. rw left_shape. exists answer. split; [exact computed|].
 rw verdict. cbn. split; intros [chain]; apply sq.
 - exact (PCUICConversionChain.chain_lower inner ws' leq chain).
 - exact (PCUICConversionChain.chain_raise inner ws' leq chain).
Qed.

Theorem template_split_type_lift_right_agreement (parent : template_type_origin (Σ := Σ)) t t' Y
 (right_shape : parent.(types_right).(problem_left) = tUp t t' Y)
 (head : ∥ C.whnf Σ parent.(types_right).(problem_context) parent.(types_right).(problem_left) ∥)
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child, template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_right parent) as [right_typed]. rw right_shape in right_typed.
 destruct (PCUICConversionBoundary.inversion_tUp right_typed) as [inner [wt' leq]].
 pose proof parent.(types_contexts) as [contexts].
 pose proof (common := PCUICSafeConversionElChains.ctx_moves_typing wfΣ contexts inner).
 pose (child := template_type_lift_right parent Y t (sq inner)).
 assert (lower : template_simulation_lt (simulation_types child) (simulation_types parent)).
 { apply template_simulation_right_lower; [exact supported|reflexivity|].
   assert (right_supported : view_problem_supported parent.(types_right)).
   { destruct supported as [[cert [l [r [eq [hl hr]]]]]]. exact (sq (@existT _ _ r hr)). }
   exact (retained_lift_core_lower (sq wfΣ) (sq hInj) (sq hNorm) parent.(types_right) t t' Y
     parent.(types_right_sort) parent.(types_right_kind) parent.(types_right_shape)
     (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ parent.(types_right_shape))
     head right_shape right_supported (template_type_self wfΣ _ Y t (sq inner))
     eq_refl eq_refl eq_refl eq_refl). }
 destruct (earlier child lower) as [answer [computed verdict]].
 unfold template_split_type_agreement. rw right_shape. exists answer. split; [exact computed|].
 rw verdict. cbn. split; intros [chain]; apply sq; apply PCUICConversionChain.chain_sym.
 - exact (PCUICConversionChain.chain_lower common wt' leq (PCUICConversionChain.chain_sym chain)).
 - exact (PCUICConversionChain.chain_raise common wt' leq (PCUICConversionChain.chain_sym chain)).
Qed.
End LiftedTypes.

End TemplateConversionTwoContextsMixedTypes.

(** * [TemplateConversionTwoContextsTypeReduction] *)
From MetaRocq.PCUIC Require PCUICClosedTyp.
Module TemplateConversionTwoContextsTypeReduction.
Arguments existT {A P}.
(** Type comparison after head reduction uses the same exposed worker, even
    when comparison of the endpoints would take the early shortcut. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICConversionBoundary PCUICAlphaAdmissible.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICContextConversionTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionTwoContextsTypeValues TemplateConversionSplitNeutrals.TemplateConversionTwoContextsRelevance TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsMixedTypes PartialFixpoint TemplateSyntaxEquality.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_type_worker universes Γ Δ t u : TemplateSplit.action bool :=
 match t,u with
 | Ast.tSort x, Ast.tSort y => TemplateSplit.pure (universes.(template_sort_compare) x y)
 | Ast.tProd na A B, Ast.tProd nb D E =>
   if eqb na.(binder_relevance) nb.(binder_relevance) then
     TemplateSplit.and_then (TemplateSplit.types Γ Δ A D) (fun _ =>
       TemplateSplit.types (Ast.Env.vass na A :: Γ) (Ast.Env.vass nb D :: Δ) B E)
   else TemplateSplit.pure (Some false)
 | _,_ => TemplateSplit.neutral Γ Δ t u
 end.

Section Execution.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_type_worker_shortcut Γ Δ t u
 (shortcut : template_partial_shortcut t u = true) :
 exec (template_split_type_worker universes Γ Δ t u) (Some true).
Proof.
 destruct t; destruct u; try (apply template_backend_neutral;
   apply template_split_neutral_shortcut; exact shortcut).
 - cbn [template_partial_shortcut eqb_template_term template_surface_step] in shortcut.
   destruct (eqb s s0) eqn:same; [|discriminate shortcut].
   apply ReflectEq.eqb_eq in same. subst s0.
   change (exec (TemplateSplit.pure (Some (normal_sort_eqb Σ s s))) (Some true)).
   rw normal_sort_eqb_refl. constructor.
 - destruct (template_partial_shortcut_product_components _ _ _ _ _ _ shortcut)
     as [names [domains codomains]].
   change (binder_relevance na = binder_relevance na0) in names.
   cbn [template_split_type_worker]. rw names ReflectEq.eqb_refl.
   apply template_backend_and_true; apply template_backend_compare;
     apply template_backend_compare_shortcut; assumption.
Qed.

Lemma template_split_head_known Γ t h result
 (known : graph body (split_local (request_whnf Γ t)) (Some h))
 (computed : exec (TemplateSplit.head Γ t) result) : result = Some h.
Proof.
 exact (graph_functional body _ _ _
   (template_split_call_inv declarations universes (split_local (request_whnf Γ t)) result computed) known).
Qed.

Lemma template_split_type_worker_of_comparison Γ Δ t u result
 (left : graph body (split_local (request_whnf Γ t)) (Some t))
 (right : graph body (split_local (request_whnf Δ u)) (Some u))
 (compared : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result) :
 exec (template_split_type_worker universes Γ Δ t u) result.
Proof.
 apply orec_graph_returns in compared. TemplateConversionSplitNeutrals.template_backend_unfold_in backend compared.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result) in compared.
 unfold TemplateSplit.compare_step in compared.
 destruct (template_partial_shortcut t u) eqn:shortcut.
 - pose proof (orec_returns_ret_inv body _ _ compared) as same. subst result.
   now apply template_split_type_worker_shortcut.
 - cbn [Sort.is_sprop Sort.super] in compared.
   rw (template_native_disjoint_stopped declarations universes Γ t u left) in compared.
   destruct (template_split_bind_inv declarations universes _ _ _ compared)
     as [[failed _]|[A [runA rest]]].
   { discriminate (template_split_head_sort_result declarations universes Γ Sort.type0 None failed). }
   pose proof (template_split_head_sort_result declarations universes Γ Sort.type0 _ runA) as sameA.
   injection sameA as ->.
   destruct (template_split_bind_inv declarations universes _ _ _ rest)
     as [[failed _]|[B [runB tail]]].
   { discriminate (template_split_head_sort_result declarations universes Δ Sort.type0 None failed). }
   pose proof (template_split_head_sort_result declarations universes Δ Sort.type0 _ runB) as sameB.
   injection sameB as ->.
   destruct (template_split_bind_inv declarations universes _ _ _ tail)
     as [[failed _]|[t' [runt rest']]].
   { discriminate (template_split_head_known Γ t t None left failed). }
   pose proof (template_split_head_known Γ t t _ left runt) as samet. injection samet as ->.
   destruct (template_split_bind_inv declarations universes _ _ _ rest')
     as [[failed _]|[u' [runu worker]]].
   { discriminate (template_split_head_known Δ u u None right failed). }
   pose proof (template_split_head_known Δ u u _ right runu) as sameu. injection sameu as ->.
   exact worker.
Qed.

Lemma template_split_type_comparison_prefix Γ Δ t u t' u' result
 (shortcut : template_partial_shortcut t u = false)
 (binary : template_native_disjoint t u = false)
 (left : graph body (split_local (request_whnf Γ t)) (Some t'))
 (right : graph body (split_local (request_whnf Δ u)) (Some u'))
 (stoppedL : graph body (split_local (request_whnf Γ t')) (Some t'))
 (stoppedR : graph body (split_local (request_whnf Δ u')) (Some u'))
 (compared : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t' u') result) :
 graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result.
Proof.
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ (Ast.tSort Sort.type0)
   (Sort.super Sort.type0) Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) t u) result).
 unfold TemplateSplit.compare_step. rw shortcut binary. cbn [Sort.is_sprop Sort.super].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head, template_backend_whnf_sort|].
 eapply template_backend_bind; [apply template_backend_head; exact left|].
 eapply template_backend_bind; [apply template_backend_head; exact right|].
 exact (template_split_type_worker_of_comparison Γ Δ t' u' result stoppedL stoppedR compared).
Qed.
End Execution.

Section Certificates.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_nontrivial_red_size Γ t u (red : C.whred Σ Γ t u) :
 t <> u -> 1 < csize red.
Proof.
 unfold C.whred in red. depelim red; [contradiction|].
 pose proof (certified_derivation_size_positive _ red1).
 pose proof (certified_derivation_size_positive _ red2).
 intro different. change (1 < S (csize red1 + csize red2)). lia.
Qed.

Lemma template_split_type_endpoint Γ t u S n (normal : C.deep_type Σ Γ t n S)
 (trace : C.whred Σ Γ t u) (head : C.whnf Σ Γ u) :
 exists residual : C.deep_type Σ Γ u n S,
   ∥ convSpec0 typing Σ Γ  t u (tSort S) ∥ /\
   csize residual <= csize normal /\ (t <> u -> csize residual < csize normal).
Proof.
 unfold C.deep_type in normal. depelim normal. depelim normal1.
 assert (same : A' = u).
 { exact (whnf_reduct_unique wfΣ hNorm hInj normal1_1 normal1_2 trace head). }
 subst A'.
 pose (typed := (conv_typing wfΣ _  _ _ _ c).2).
 pose (residual := C.dn_type_red Σ Γ u u n S
   (C.dn_red_type Σ Γ u u S typed (C.dn_red_refl Σ Γ u) normal1_2
     (conv_Refl typing Σ Γ  u (tSort S) typed)) normal2).
 exists residual. split; [exact (sq c)|].
 pose proof (positive := certified_derivation_size_positive _ normal1_1).
 split.
 - change (Datatypes.S (Datatypes.S (1 + csize normal1_2) + csize normal2) <=
     Datatypes.S (Datatypes.S (csize normal1_1 + csize normal1_2) + csize normal2)). lia.
 - intro different. pose proof (template_split_nontrivial_red_size _ _ _ normal1_1 different).
   change (Datatypes.S (Datatypes.S (1 + csize normal1_2) + csize normal2) <
     Datatypes.S (Datatypes.S (csize normal1_1 + csize normal1_2) + csize normal2)). lia.
Qed.

Lemma template_split_normal_type_endpoint Γ t u S ns n nS
 (normal : C.deep_normal Σ Γ t n (tSort S) nS ns) (nonproof : Sort.is_sprop ns = false)
 (trace : C.whred Σ Γ t u) (head : C.whnf Σ Γ u) :
 exists residual : C.deep_normal Σ Γ u n (tSort S) nS ns,
   ∥ convSpec0 typing Σ Γ  t u (tSort S) ∥ /\
   csize residual <= csize normal /\ (t <> u -> csize residual < csize normal).
Proof.
 unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
 pose proof normal1 as boundary. depelim boundary.
 pose proof (red_from_sort boundary1) as ->.
 depelim normal2.
 assert (same : t' = u).
 { exact (whnf_reduct_unique wfΣ hNorm hInj normal2_1 normal2_2 trace head). }
 subst t'.
 pose (typed := (conv_typing wfΣ _  _ _ _ c).2).
 pose (residual := C.dn_normal_red Σ Γ u u (tSort S) (tSort S) n nS ns normal1
   (C.dn_red_term Σ Γ u u (tSort S) ns t0 typed (C.dn_red_refl Σ Γ u) normal2_2
     (conv_Refl typing Σ Γ  u (tSort S) typed)) normal3 e).
 exists residual. split; [exact (sq c)|].
 pose proof (positive := certified_derivation_size_positive _ normal2_1).
 split.
 - change (Datatypes.S (csize normal1 + Datatypes.S (1 + csize normal2_2) + csize normal3) <=
     Datatypes.S (csize normal1 + Datatypes.S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
 - intro different. pose proof (template_split_nontrivial_red_size _ _ _ normal2_1 different).
   change (Datatypes.S (csize normal1 + Datatypes.S (1 + csize normal2_2) + csize normal3) <
     Datatypes.S (csize normal1 + Datatypes.S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
Qed.
End Certificates.

Section Representations.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_split_sorted_endpoint_represents (p : view_problem (Σ := Σ)) certificate S u
 (value : p.(problem_kind) = CompareValue) (shape : p.(problem_type) = tSort S)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate)
 (trace : C.whred Σ p.(problem_context) p.(problem_left) u)
 (head : C.whnf Σ p.(problem_context) u) :
 exists (typed : ∥ typing Σ p.(problem_context) u p.(problem_type) ∥) residual,
   view_problem_represents (view_problem_after_left_step p u typed) residual /\
   ∥ convSpec0 typing Σ p.(problem_context)  p.(problem_left) u p.(problem_type) ∥ /\
   comparison_certificate_size residual <= comparison_certificate_size certificate /\
   (p.(problem_left) <> u -> comparison_certificate_size residual < comparison_certificate_size certificate).
Proof.
 destruct p as [Γ t v A s kind ht hv sorted]. cbn in *. subst kind A.
 destruct represented as [[ns [n [nS [normal [relevance ->]]]]]|[R [same [n [normal ->]]]]].
 - destruct (template_split_normal_type_endpoint wfΣ hInj hNorm Γ t u S ns n nS normal
     (eq_trans relevance nonproof) trace head) as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_normal_soundness Σ _ _ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + left. exists ns, n, nS, residual. split; [exact relevance|reflexivity].
   + exact (conj converted (conj bounded strict)).
 - injection same as <-.
   destruct (template_split_type_endpoint wfΣ hInj hNorm Γ t u S n normal trace head)
     as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_type_has_type Σ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + right. exists S. split; [reflexivity|]. exists n, residual. reflexivity.
   + exact (conj converted (conj bounded strict)).
Qed.
End Representations.

Definition template_split_type_endpoints {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (p : template_type_origin (Σ := Σ)) t u
 (typedL : ∥ typing Σ p.(types_left).(problem_context) t p.(types_left).(problem_type) ∥)
 (typedR : ∥ typing Σ p.(types_right).(problem_context) u p.(types_right).(problem_type) ∥) :
 template_type_origin (Σ := Σ) :=
 {| types_left := view_problem_after_left_step p.(types_left) t typedL;
    types_right := view_problem_after_left_step p.(types_right) u typedR;
    types_left_sort := p.(types_left_sort); types_right_sort := p.(types_right_sort);
    types_left_kind := eq_refl; types_right_kind := eq_refl;
    types_left_shape := p.(types_left_shape); types_right_shape := p.(types_right_shape);
    types_contexts := p.(types_contexts) |}.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_type_endpoints_conversion (p : template_type_origin (Σ := Σ)) t u
 (left : ∥ convSpec0 typing Σ p.(types_left).(problem_context)
   p.(types_left).(problem_left) t p.(types_left).(problem_type) ∥)
 (right : ∥ convSpec0 typing Σ p.(types_right).(problem_context)
   p.(types_right).(problem_left) u p.(types_right).(problem_type) ∥) :
 ∥ PCUICConversionChain.Chain Σ p.(types_left).(problem_context)
   p.(types_left).(problem_left) p.(types_right).(problem_left) ∥ <->
 ∥ PCUICConversionChain.Chain Σ p.(types_left).(problem_context) t u ∥.
Proof.
 destruct left as [left], right as [right].
 rw p.(types_left_shape) in left. rw p.(types_right_shape) in right.
 destruct p.(types_contexts) as [contexts].
 pose proof (right_common := PCUICSafeConversionElChains.ctx_moves_conv wfΣ contexts right).
 pose proof (back := conv_Sym typing Σ _  _ _ _ left).
 pose proof (back_right := conv_Sym typing Σ _  _ _ _ right_common).
 split; intros [chain]; apply sq.
 - refine (PCUICConversionChain.chain_cons (_; back) _).
   refine (PCUICConversionChain.chain_trans chain _).
   exact (PCUICConversionChain.chain_cons (_; right_common) (PCUICConversionChain.chain_nil _ _ _)).
 - refine (PCUICConversionChain.chain_cons (_; left) _).
   refine (PCUICConversionChain.chain_trans chain _).
   exact (PCUICConversionChain.chain_cons (_; back_right) (PCUICConversionChain.chain_nil _ _ _)).
Qed.

Theorem template_split_reducing_types_agreement (p : template_type_origin (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_types p)) evidence)
 (shortcut : template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left)) = false)
 (stopped : C.whnf Σ p.(types_left).(problem_context) p.(types_left).(problem_left) ->
   C.whnf Σ p.(types_right).(problem_context) p.(types_right).(problem_left) ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_types : forall child residual,
   template_partial_represents (partial_comparison (simulation_types child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p.
Proof.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 pose proof (positiveL := template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_left_shape)).
 pose proof (positiveR := template_sorted_problem_nonproof wfΣ hInj hNorm _ _ p.(types_right_shape)).
 destruct (template_partial_problem_head p.(types_left) left p.(types_left_kind) positiveL repL)
   as [queryL smallerL].
 destruct (template_partial_problem_head p.(types_right) right p.(types_right_kind) positiveR repR)
   as [queryR smallerR].
 destruct (template_split_sorted_endpoint_represents wfΣ hInj hNorm p.(types_left) left
   p.(types_left_sort) queryL.(head_task_end) p.(types_left_kind) p.(types_left_shape) positiveL repL
   queryL.(head_task_red) queryL.(head_task_stop))
   as [typedL [resL [selectedL [convertedL [boundL strictL]]]]].
 destruct (template_split_sorted_endpoint_represents wfΣ hInj hNorm p.(types_right) right
   p.(types_right_sort) queryR.(head_task_end) p.(types_right_kind) p.(types_right_shape) positiveR repR
   queryR.(head_task_red) queryR.(head_task_stop))
   as [typedR [resR [selectedR [convertedR [boundR strictR]]]]].
 assert (moved_or : (p.(types_left).(problem_left) <> queryL.(head_task_end) \/
   p.(types_right).(problem_left) <> queryR.(head_task_end)) \/
   (p.(types_left).(problem_left) = queryL.(head_task_end) /\
    p.(types_right).(problem_left) = queryR.(head_task_end))).
 { destruct (eq_dec p.(types_left).(problem_left) queryL.(head_task_end)) as [sameL|differentL];
     [|left; left; exact differentL].
   destruct (eq_dec p.(types_right).(problem_left) queryR.(head_task_end)) as [sameR|differentR];
     [right; split; assumption|left; right; exact differentR]. }
 destruct moved_or as [moved|[sameL sameR]].
 2: { apply stopped; [rw sameL; exact queryL.(head_task_stop)|rw sameR; exact queryR.(head_task_stop)]. }
 pose (child := template_split_type_endpoints p queryL.(head_task_end) queryR.(head_task_end) typedL typedR).
 assert (selected : template_partial_represents (partial_comparison (simulation_types child)) ([resL;resR],0)).
 { split; [|reflexivity]. exists resL, resR. exact (conj eq_refl (conj selectedL selectedR)). }
 assert (smaller : template_partial_evidence_lt ([resL;resR],0) evidence).
 { left. rw forest.
   change (comparison_certificate_size resL + (comparison_certificate_size resR + 0) <
     comparison_certificate_size left + (comparison_certificate_size right + 0)).
   destruct moved as [movedL|movedR];
     [specialize (strictL movedL)|specialize (strictR movedR)]; lia. }
 pose proof (computed := earlier_types child ([resL;resR],0) selected smaller).
 assert (head_lower : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_head_task_size query < comparison_certificate_size left \/
   template_head_task_size query < comparison_certificate_size right ->
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence).
 { intros Γ t query bound. left. cbn [fst]. rw template_task_forest_size forest.
   change (template_head_task_size query <
     comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct p.(types_left).(problem_left_typed) as [sourceL].
 destruct p.(types_right).(problem_left_typed) as [sourceR].
 destruct p.(types_left).(problem_type_sorted) as [hrelL].
 assert (relL : is_relevant typing Σ p.(types_left).(problem_context) p.(types_left).(problem_type)).
 { exists p.(types_left).(problem_sort).
   split; [exact hrelL|constructor; clear -positiveL; destruct p.(types_left).(problem_sort);
     first [reflexivity|discriminate positiveL]]. }
 destruct p.(types_right).(problem_type_sorted) as [hrelR].
 assert (relR : is_relevant typing Σ p.(types_right).(problem_context) p.(types_right).(problem_type)).
 { exists p.(types_right).(problem_sort).
   split; [exact hrelR|constructor; clear -positiveR; destruct p.(types_right).(problem_sort);
     first [reflexivity|discriminate positiveR]]. }
 pose proof (runL := earlier_heads _ _ queryL (head_lower _ _ queryL (or_introl smallerL)) _ sourceL relL).
 pose proof (runR := earlier_heads _ _ queryR (head_lower _ _ queryR (or_intror smallerR)) _ sourceR relR).
 pose (stopL := {| head_task_end := queryL.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryL.(head_task_end); head_task_stop := queryL.(head_task_stop) |}).
 pose (stopR := {| head_task_end := queryR.(head_task_end);
   head_task_red := C.dn_red_refl Σ _ queryR.(head_task_end); head_task_stop := queryR.(head_task_stop) |}).
 assert (stoppedL_lower : template_head_task_size stopL < comparison_certificate_size left).
 { pose proof (certified_derivation_size_positive _ queryL.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopL head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryL.(head_task_stop) < comparison_certificate_size left). lia. }
 assert (stoppedR_lower : template_head_task_size stopR < comparison_certificate_size right).
 { pose proof (certified_derivation_size_positive _ queryR.(head_task_red)).
   unfold template_head_task_size in *. cbn [stopR head_task_red head_task_stop].
   change (1 + certified_derivation_size _ queryR.(head_task_stop) < comparison_certificate_size right). lia. }
 pose proof typedL as [endL]. pose proof typedR as [endR].
 pose proof (stoppedL := earlier_heads _ _ stopL (head_lower _ _ stopL (or_introl stoppedL_lower)) _ endL relL).
 pose proof (stoppedR := earlier_heads _ _ stopR (head_lower _ _ stopR (or_intror stoppedR_lower)) _ endR relR).
 pose proof (same_conversion := template_split_type_endpoints_conversion p _ _ convertedL convertedR).
 destruct computed as [answer [graph_computed verdict]].
 unfold template_split_type_agreement. exists answer. split.
 - exact (template_split_type_comparison_prefix declarations _ _ _ _ _ _ _ shortcut
     ltac:(destruct (template_type_origin_left p) as [code];
       eapply (template_native_disjoint_code_false wfΣ hNorm hInj); exact code)
     runL runR stoppedL stoppedR graph_computed).
 - split; intro yes; [apply same_conversion, verdict, yes|apply verdict, same_conversion, yes].
Qed.

End Agreement.
End TemplateConversionTwoContextsTypeReduction.

(** * [TemplateConversionTwoContextsValueEndpoints] *)
Module TemplateConversionTwoContextsValueEndpoints.
Arguments existT {A P}.
(** Weak-head endpoints retain the assigned type and the remaining deep
    certificate. A nontrivial head reduction strictly decreases its size. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICClosedTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView TemplateConversionTwoContextsTypeReduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Endpoints.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_normal_value_endpoint Γ t u n A nA s
 (normal : C.deep_normal Σ Γ t n A nA s) (nonproof : Sort.is_sprop s = false)
 (trace : C.whred Σ Γ t u) (head : C.whnf Σ Γ u) :
 exists residual : C.deep_normal Σ Γ u n A nA s,
   ∥ convSpec0 typing Σ Γ  t u A ∥ /\
   csize residual <= csize normal /\ (t <> u -> csize residual < csize normal).
Proof.
 pose proof (source := C.deep_normal_soundness Σ _ _ _ _ _ _ normal).
 unfold C.deep_normal in normal. depelim normal; [|discriminate nonproof].
 depelim normal2.
 assert (same : t' = u).
 { exact (whnf_reduct_unique wfΣ hNorm hInj normal2_1 normal2_2 trace head). }
 subst t'.
 pose (typed := (conv_typing wfΣ _  _ _ _ c).2).
 pose (residual := C.dn_normal_red Σ Γ u u A A' n nA s normal1
   (C.dn_red_term Σ Γ u u A' s t1 typed (C.dn_red_refl Σ Γ u) normal2_2
     (conv_Refl typing Σ Γ  u A' typed)) normal3 e).
 exists residual. split.
 - apply sq. exact (conversion_retype wfΣ c source).
 - pose proof (positive := certified_derivation_size_positive _ normal2_1). split.
   + change (S (csize normal1 + S (1 + csize normal2_2) + csize normal3) <=
       S (csize normal1 + S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
   + intro different. pose proof (template_split_nontrivial_red_size _ _ _ normal2_1 different).
     change (S (csize normal1 + S (1 + csize normal2_2) + csize normal3) <
       S (csize normal1 + S (csize normal2_1 + csize normal2_2) + csize normal3)). lia.
Qed.

Theorem template_split_value_endpoint_represents (p : view_problem (Σ := Σ)) certificate u
 (value : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate)
 (trace : C.whred Σ p.(problem_context) p.(problem_left) u)
 (head : C.whnf Σ p.(problem_context) u) :
 exists (typed : ∥ typing Σ p.(problem_context) u p.(problem_type) ∥) residual,
   view_problem_represents (view_problem_after_left_step p u typed) residual /\
   ∥ convSpec0 typing Σ p.(problem_context)  p.(problem_left) u p.(problem_type) ∥ /\
   comparison_certificate_size residual <= comparison_certificate_size certificate /\
   (p.(problem_left) <> u -> comparison_certificate_size residual < comparison_certificate_size certificate).
Proof.
 destruct p as [Γ t v A s kind ht hv sorted]. cbn in *. subst kind.
 destruct represented as [[ns [n [nA [normal [relevance ->]]]]]|[S [same [n [normal ->]]]]].
 - destruct (template_split_normal_value_endpoint Γ t u n A nA ns normal
     (eq_trans relevance nonproof) trace head) as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_normal_soundness Σ _ _ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + left. exists ns, n, nA, residual. split; [exact relevance|reflexivity].
   + exact (conj converted (conj bounded strict)).
 - change (A = tSort S) in same. subst A.
   destruct (template_split_type_endpoint wfΣ hInj hNorm Γ t u S n normal trace head)
     as [residual [converted [bounded strict]]].
   pose (typed := sq (C.deep_type_has_type Σ _ _ _ _ residual)).
   exists typed, (pack_comparison_certificate residual). split.
   + right. exists S. split; [reflexivity|]. exists n, residual. reflexivity.
   + exact (conj converted (conj bounded strict)).
Qed.
End Endpoints.

Definition template_split_value_endpoints {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (parent : origin_view_problem (Σ := Σ)) t u
 (typedL : ∥ typing Σ parent.(origin_request).(problem_context) t parent.(origin_request).(problem_type) ∥)
 (typedR : ∥ typing Σ parent.(request_origin).(origin_context) u parent.(request_origin).(origin_type) ∥)
 (convertedR : ∥ convSpec0 typing Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) u parent.(request_origin).(origin_type) ∥) : origin_view_problem :=
 origin_after_right_step (sq wfΣ) (origin_after_left_step parent t typedL) u typedR convertedR.

Section Origins.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_split_value_endpoints_represents (parent : origin_view_problem (Σ := Σ))
 t u typedL typedR convertedR resL resR
 (repL : view_problem_represents (view_problem_after_left_step parent.(origin_request) t typedL) resL)
 (repR : view_problem_represents (view_problem_after_left_step (origin_problem parent.(request_origin)) u typedR) resR) :
 template_partial_represents (partial_comparison
   (simulation_value (template_split_value_endpoints wfΣ parent t u typedL typedR convertedR))) ([resL;resR],0).
Proof.
 split; [|reflexivity]. exists resL,resR. split; [reflexivity|]. split.
 - eapply view_problem_represents_same_left; [reflexivity|exact repL].
 - eapply view_problem_represents_same_left; [reflexivity|exact repR].
Qed.

Lemma template_split_value_endpoints_conversion (parent : origin_view_problem (Σ := Σ))
 t u typedL typedR convertedR
 (convertedL : ∥ convSpec0 typing Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) t parent.(origin_request).(problem_type) ∥) :
 let child := template_split_value_endpoints wfΣ parent t u typedL typedR convertedR in
 ∥ convSpec0 typing Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)
   parent.(origin_request).(problem_type) ∥ <->
 ∥ convSpec0 typing Σ child.(origin_request).(problem_context)
   child.(origin_request).(problem_left) child.(origin_request).(problem_right)
   child.(origin_request).(problem_type) ∥.
Proof.
 intro child.
 pose proof (origin_conversion_common (sq wfΣ) parent.(request_origin) u convertedR) as [right].
 destruct convertedL as [left].
 destruct parent.(origin_request).(problem_left_typed) as [source].
 pose proof (closed := typing_closed_context (wfΣ := wfΣ) source).
 split; intros [converted]; apply sq.
 - eapply conv_Trans; [exact closed|now apply conv_Sym|].
   eapply conv_Trans; [exact closed|exact converted|exact right].
 - eapply conv_Trans; [exact closed|exact left|].
   eapply conv_Trans; [exact closed|exact converted|now apply conv_Sym].
Qed.
End Origins.

Section RetainedOrigins.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).

Theorem template_split_retained_value_endpoints (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (queryL : template_head_task (Σ := Σ) parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (queryR : template_head_task (Σ := Σ) parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 exists (typedL : ∥ typing Σ parent.(origin_request).(problem_context) queryL.(head_task_end)
   parent.(origin_request).(problem_type) ∥)
 (typedR : ∥ typing Σ parent.(request_origin).(origin_context) queryR.(head_task_end)
   parent.(request_origin).(origin_type) ∥)
 (convertedR : ∥ convSpec0 typing Σ parent.(request_origin).(origin_context)
   parent.(origin_request).(problem_right) queryR.(head_task_end) parent.(request_origin).(origin_type) ∥),
 let child := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR in
 exists residual,
   template_partial_represents (partial_comparison (simulation_value child)) (residual,0) /\
   comparison_forest_size residual <= comparison_forest_size evidence.1 /\
   ((parent.(origin_request).(problem_left) <> queryL.(head_task_end) \/
     parent.(origin_request).(problem_right) <> queryR.(head_task_end)) ->
     template_partial_evidence_lt (residual,0) evidence) /\
   (∥ convSpec0 typing Σ parent.(origin_request).(problem_context)
      parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type) ∥ <->
    ∥ convSpec0 typing Σ child.(origin_request).(problem_context)
      child.(origin_request).(problem_left) child.(origin_request).(problem_right) child.(origin_request).(problem_type) ∥).
Proof.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_split_value_endpoint_represents wfΣ hInj hNorm parent.(origin_request) left queryL.(head_task_end)
   value nonproof repL queryL.(head_task_red) queryL.(head_task_stop))
   as [typedL [resL [selectedL [convertedL [boundL strictL]]]]].
 destruct (template_split_value_endpoint_represents wfΣ hInj hNorm (origin_problem parent.(request_origin)) right queryR.(head_task_end)
   value own_nonproof repR queryR.(head_task_red) queryR.(head_task_stop))
   as [typedR [resR [selectedR [convertedR [boundR strictR]]]]].
 exists typedL,typedR,convertedR. cbn zeta. exists [resL;resR]. split.
 - exact (template_split_value_endpoints_represents wfΣ parent _ _ typedL typedR convertedR resL resR selectedL selectedR).
 - split.
   + rw forest. change (comparison_certificate_size resL + (comparison_certificate_size resR + 0) <=
       comparison_certificate_size left + (comparison_certificate_size right + 0)). lia.
   + split.
     * intros [different|different]; left; cbn [fst]; rw forest.
       all: change (comparison_certificate_size resL + (comparison_certificate_size resR + 0) <
         comparison_certificate_size left + (comparison_certificate_size right + 0)).
       -- specialize (strictL different). lia.
       -- specialize (strictR different). lia.
     * exact (template_split_value_endpoints_conversion wfΣ parent _ _ typedL typedR convertedR convertedL).
Qed.
End RetainedOrigins.
End TemplateConversionTwoContextsValueEndpoints.

(** * [TemplateConversionTwoContextsRecords] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection.
Module TemplateConversionTwoContextsRecords.
Arguments existT {A P}.
(** Record eta compares the parameters and projections retained by each
    operand's original normalization certificate. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICGlobalEnv PCUICCtxInst PCUICConversionBoundary PCUICEquality PCUICLiftSubst PCUICContextSubst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionAgreements.TemplateConversionGlobalPositive TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope TemplateConversionPartialProofs.TemplateConversionPartialSimulation PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionCase TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsLocalModel TemplateConversionTwoContextsNeutralValues TemplateConversionSplitNeutrals.TemplateConversionTwoContextsFunctions TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsTelescopeArguments TemplateConversionTwoContextsValueEndpoints PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_instance_telescope_shape tel inst inst' :
 Forall2 template_split_telescope_shape (List.rev (subst_instance inst tel))
   (List.rev (subst_instance inst' tel)).
Proof.
 apply Forall2_rev. induction tel as [|[na [b|] A s] tel ih]; constructor; try exact ih;
   split; reflexivity.
Qed.
Lemma template_split_cstr_telescope_shape ind md cd inst inst' :
 Forall2 template_split_telescope_shape (List.rev (cstr_telescope ind md cd inst))
   (List.rev (cstr_telescope ind md cd inst')).
Proof.
 unfold cstr_telescope, app_context. rw !List.rev_app_distr.
 apply Forall2_app; apply template_split_instance_telescope_shape.
Qed.

Section Records.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_record_graph Γ Δ ind inst args inst' args' t u f g s r md id cd answer
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (consistent' : consistent_instance_ext Σ md.(ind_universes) inst')
 (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
 (nonproof : Sort.is_sprop s = false)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (binary : template_native_disjoint (trans t) (trans u) = false)
 (left_head : graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans f)))
 (right_head : graph body (split_local (request_whnf (trans_local Δ) (trans u))) (Some (trans g)))
 (walk : exec (TemplateSplit.telescope (trans_local Γ) (trans_local Δ) [] []
   (trans_local (List.rev (cstr_telescope ind md cd inst)))
   (trans_local (List.rev (cstr_telescope ind md cd inst')))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args f))
   (map trans (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' g))) (Some answer)) :
 graph body (split_compare (trans_local Γ) (trans (tInd ind inst args)) s
   (trans_local Δ) (trans (tInd ind inst' args')) r (trans t) (trans u)) (Some answer).
Proof.
 destruct (template_view_constructor _ _ translated _ _ _ _ _ declared)
   as [rmd [rid [[block one] lookup]]].
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes (trans_local Γ)
   (trans (tInd ind inst args)) s (trans_local Δ) (trans (tInd ind inst' args')) r (trans t) (trans u)) (Some answer)).
 unfold TemplateSplit.compare_step. rw shortcut nonproof binary. cbn [andb].
 eapply template_backend_bind.
 { apply template_backend_head. apply (template_partial_simulate_ind declarations universes
     (model := template_split_local_model declarations universes)). }
 eapply template_backend_bind.
 { apply template_backend_head. apply (template_partial_simulate_ind declarations universes
     (model := template_split_local_model declarations universes)). }
 rw (template_split_nonproduct_match (trans (tInd ind inst args))
   (trans (tInd ind inst' args')) _ _ _ ltac:(destruct args; exact I)
   ltac:(destruct args'; exact I)).
 eapply template_backend_bind; [apply template_backend_head; exact left_head|].
 eapply template_backend_bind; [apply template_backend_head; exact right_head|].
 cbn [trans]. rw !AstUtils.decompose_app_mkApps; try reflexivity.
 cbn [fst snd]. rw lookup (template_translated_eta_record _ _ _ _ _ _ one) record.
 cbn [orb]. rw ReflectEq.eqb_refl.
 unfold TemplateSplit.record_step. rw lookup.
 cbn [TemplateSplit.bind TemplateSplit.pure orec_bind].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ one) nth_error_map (proj2 declared).
 cbn [TemplateSplit.bind TemplateSplit.pure orec_bind].
 apply normal_instance_eqb_spec in instances.
 apply template_backend_and_true.
 { change (exec (TemplateSplit.pure ((template_universes Σ).(template_instance_compare) inst inst')) (Some true)).
   rw template_universes_instance_eqb instances. constructor. }
 rw (template_constructor_telescope_trans ind md cd rmd inst block consistent)
   (template_constructor_telescope_trans ind md cd rmd inst' block consistent').
 rw !map_app in walk.
 rw (template_record_projections_trans ind md id rmd rid inst args f _ _ _ _ block one)
   (template_record_projections_trans ind md id rmd rid inst' args' g _ _ _ _ block one) in walk.
 exact walk.
Qed.

(** A record with eta is never movable, so its nodes never meet through
    [conv_up_Ind] (TO_REVIEW note 162). *)
Lemma template_split_record_var_absurd {ind md id md0 id0 v} :
 declared_inductive Σ ind md id -> declared_inductive Σ ind md0 id0 ->
 eta_record id = true -> ind_var ind md0 id0 = Some v -> False.
Proof.
 intros d d0 r hv.
 destruct (declared_inductive_inj (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)) as [e1 e2]. subst md0 id0.
 destruct (PCUICChainCollapse.ind_var_movable _ _ _ _ hv) as [hm _].
 unfold ind_movable in hm. rw r in hm. discriminate hm.
Qed.

Theorem template_split_record_walk_agreement (parent : origin_view_problem (Σ := Σ))
 ind inst args inst' args' md id cd
 (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (headL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (headR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 exists answer, exec (TemplateSplit.telescope (trans_local parent.(origin_request).(problem_context))
     (trans_local parent.(request_origin).(origin_context)) [] []
     (trans_local (List.rev (cstr_telescope ind md cd inst)))
     (trans_local (List.rev (cstr_telescope ind md cd inst')))
     (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args parent.(origin_request).(problem_left)))
     (map trans (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' parent.(origin_request).(problem_right)))) (Some answer) /\
   (answer = true <-> ∥ convSpec0 typing Σ parent.(origin_request).(problem_context)
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type) ∥).
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rw shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rw shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rw own_shape in own.
 pose proof (origin_typed_common (sq wfΣ) parent.(request_origin)) as commonOwn. rw own_shape in commonOwn.
 pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
 pose proof (origin_sorted_common (sq wfΣ) parent.(request_origin)) as [ownSorted]. rw own_shape in ownSorted.
 pose proof (origin_assigned_type_chain (sq wfΣ) parent.(request_origin)) as [chained].
 rw shape own_shape in chained.
 destruct (PCUICChainCollapse.chain_ind_collapse wfΣ hNorm hInj sorted chained) as [converted|nodes].
 2: { exfalso. destruct nodes as [i0 [u0 [u0' [a0 [a0' [md0 [id0 [v0 [eX [eY [declared0 [hv0 _]]]]]]]]]]]].
      injection eX as -> _ _. exact (template_split_record_var_absurd (proj1 declared) declared0 record hv0). }
 destruct (type_ctor_inj_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted ownSorted converted)
   as [[md' [id' [declared' [ci [ci' [instances parameters']]]]]]|[md0 [id0 [v0 [declared0 [hv0 _]]]]]].
 2: { exfalso. exact (template_split_record_var_absurd (proj1 declared) declared0 record hv0). }
 pose (parameters := ind_node_conv_walk_at (sq hInj) (sq hNorm) (sq hComparison) wfΣ (proj1 declared) instances sorted ownSorted converted).
 pose (annotations := record_eta_annotations (sq wfΣ) declared record hu commonOwn instances parameters).
 pose (commonWalk := record_eta_walk (sq wfΣ) declared record hu).
 pose (ownCommonWalk := telescope_change_right (sq wfΣ) _ _ _ _ _
   (map_squash (fun walk => conv_ctx_inst_refl_typed walk) commonWalk) annotations).
 pose proof (rightTyped := telescope_right_typing (sq wfΣ) _ _ _ _
   (record_eta_telescope_wf (sq wfΣ) declared ht) ownCommonWalk).
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [repL repR]]]] syntax].
 destruct (retained_record_arguments (sq wfΣ) (sq hInj) (sq hNorm)
   parent.(origin_request) ind inst args md id cd shape declared record value nonproof headL certL repL)
   as [n [argsL smallerL]].
 destruct (retained_record_arguments (sq wfΣ) (sq hInj) (sq hNorm)
   (origin_problem parent.(request_origin)) ind inst' args' md id cd own_shape declared record value own_nonproof headR certR repR)
   as [m [argsR smallerR]].
 assert (bounded : certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
   comparison_forest_size evidence.1).
 { rw forest. change (certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   change (certified_derivation_size _ argsL < comparison_certificate_size certL) in smallerL.
   change (certified_derivation_size _ argsR < comparison_certificate_size certR) in smallerR. lia. }
 destruct (record_eta_telescope_wf (sq wfΣ) declared ht) as [localL].
 destruct (record_eta_telescope_wf (sq wfΣ) declared own) as [localR].
 destruct rightTyped as [rightTyped].
 destruct (template_split_declared_arguments_from_shared_order wfΣ hInj hNorm declarations _ _
   parent.(request_origin).(origin_contexts) evidence earlier _ _ _ _ n m argsL argsR
   Sort.type0 (tSort Sort.type0) Sort.type0 (tSort Sort.type0) localL localR rightTyped bounded)
   as [answer [computed [correct shortcuts]]].
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 _)) argsL) as [argsL' sizeL].
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 _)) argsR) as [argsR' sizeR].
 assert (walk : exec (TemplateSplit.telescope (trans_local parent.(origin_request).(problem_context))
   (trans_local parent.(request_origin).(origin_context)) [] []
   (trans_local (List.rev (cstr_telescope ind md cd inst)))
   (trans_local (List.rev (cstr_telescope ind md cd inst')))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args parent.(origin_request).(problem_left)))
   (map trans (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' parent.(origin_request).(problem_right)))) (Some answer)).
 { apply (template_split_telescope_from_arguments declarations universes _ _ _ _ [] [] _ _ n m argsL' argsR'
     Sort.type0 (tSort Sort.type0) Sort.type0 (tSort Sort.type0) answer).
   - apply template_split_cstr_telescope_shape.
   - now rw !subst_empty. }
 exists answer. split.
 - exact walk.
 - split.
   + intro accepted. pose proof (convertedWalk := proj1 correct accepted).
     assert (typedWalk : ∥ conv_ctx_inst (typed_conv (Σ := Σ)) parent.(origin_request).(problem_context)
       (args ++ PCUICCumulativitySpec.record_projections ind md id inst args parent.(origin_request).(problem_left))
       (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' parent.(origin_request).(problem_right))
       (List.rev (cstr_telescope ind md cd inst)) ∥).
     { destruct convertedWalk as [w]. apply sq. eapply conv_ctx_inst_impl; [exact w|].
       intros a b T c. exact (c, conv_typing wfΣ _  a b T c). }
     rw shape. exact (record_eta_conversion_walk (sq wfΣ) declared record ht hu
       (telescope_change_right (sq wfΣ) _ _ _ _ _ typedWalk (conversion_pairs_sym _ _ _ annotations))).
   + intro conversion. rw shape in conversion. apply correct.
     pose (related := telescope_change_right (sq wfΣ) _ _ _ _ _
       (record_eta_conversion_walk_inverse (sq wfΣ) declared record ht hu conversion) annotations).
     destruct related as [related]. apply sq. eapply conv_ctx_inst_impl; [exact related|].
     intros a b T c. exact c.1.
Qed.
Theorem template_split_record_agreement (parent : origin_view_problem (Σ := Σ))
 ind inst args inst' args' md id cd
 (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (template_native_disjoint (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) eqn:binary.
 { exact (template_split_native_value_agreement wfΣ hInj hHeads hNorm declarations parent nonproof binary). }

 pose proof represented as retained.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 destruct (template_split_retained_value_endpoints wfΣ hInj hNorm parent evidence retained value nonproof queryL queryR)
   as [typedL [typedR [convertedR endpoints]]].
 cbn zeta in endpoints. destruct endpoints as [residual [selected [bounded [strict conversion]]]].
 pose (endpoint := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR).
 assert (earlier_endpoints : forall child child_evidence, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) child_evidence ->
   template_partial_evidence_lt child_evidence (residual,0) -> template_split_value_agreement declarations child).
 { intros child child_evidence kind child_selected smaller.
   apply (earlier child child_evidence kind child_selected). left.
   unfold template_partial_evidence_lt in smaller. cbn [fst snd] in smaller.
   destruct smaller as [smaller|[same impossible]]; lia. }
 destruct (template_split_record_walk_agreement endpoint ind inst args inst' args' md id cd
   shape own_shape declared record eq_refl nonproof (sq queryL.(head_task_stop)) (sq queryR.(head_task_stop))
   (residual,0) selected earlier_endpoints) as [answer [walk correct]].
 assert (head_lower : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_head_task_size query < comparison_certificate_size left \/
   template_head_task_size query < comparison_certificate_size right ->
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence).
 { intros Γ t query small. left. cbn [fst]. rw template_task_forest_size forest.
   change (template_head_task_size query < comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct parent.(origin_request).(problem_left_typed) as [sourceL].
 destruct parent.(request_origin).(origin_right_typed) as [sourceR].
 destruct parent.(origin_request).(problem_type_sorted) as [hrelL].
 assert (relL : PCUICCumulativitySpec.is_relevant PCUICTyping.typing Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type)).
 { nonproof_relevant hrelL nonproof. }
 destruct parent.(request_origin).(origin_type_sorted) as [hrelR].
 assert (relR : PCUICCumulativitySpec.is_relevant PCUICTyping.typing Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)).
 { nonproof_relevant hrelR own_nonproof. }
 pose proof (runL := earlier_heads _ _ queryL (head_lower _ _ queryL (or_introl smallerL)) _ sourceL relL).
 pose proof (runR := earlier_heads _ _ queryR (head_lower _ _ queryR (or_intror smallerR)) _ sourceR relR).
 pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
 pose proof (origin_sorted_common (sq wfΣ) parent.(request_origin)) as [ownSorted]. rw own_shape in ownSorted.
 pose proof (origin_assigned_type_chain (sq wfΣ) parent.(request_origin)) as [chained].
 rw shape own_shape in chained.
 destruct (PCUICChainCollapse.chain_ind_collapse wfΣ hNorm hInj sorted chained) as [converted|nodes].
 2: { exfalso. destruct nodes as [i0 [u0 [u0' [a0 [a0' [md0 [id0 [v0 [eX [eY [declared0 [hv0 _]]]]]]]]]]]].
      injection eX as -> _ _. exact (template_split_record_var_absurd (proj1 declared) declared0 record hv0). }
 destruct (type_ctor_inj_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted ownSorted converted)
   as [[md' [id' [declared' [ci [ci' [instances parameters]]]]]]|[md0 [id0 [v0 [declared0 [hv0 _]]]]]].
 2: { exfalso. exact (template_split_record_var_absurd (proj1 declared) declared0 record hv0). }
 exists answer. split.
 - rw shape in sourceL. rw own_shape in sourceR. rw shape own_shape.
   exact (template_split_record_graph _ _ ind inst args inst' args'
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)
     queryL.(head_task_end) queryR.(head_task_end)
     parent.(origin_request).(problem_sort) parent.(request_origin).(origin_sort) md id cd answer declared record
     (annotated_scrutinee_instance (wfΣ := wfΣ) (proj1 declared) sourceL)
     (annotated_scrutinee_instance (wfΣ := wfΣ) (proj1 declared) sourceR)
     instances nonproof shortcut binary runL runR walk).
 - exact (iff_trans correct (iff_sym conversion)).
Qed.

End Records.


Record template_split_record_frame {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_record_ind : inductive;
 split_record_instance : Instance.t;
 split_record_arguments : list term;
 split_record_own_instance : Instance.t;
 split_record_own_arguments : list term;
 split_record_block : mutual_inductive_body;
 split_record_body : one_inductive_body;
 split_record_constructor : constructor_body;
 split_record_type_shape : parent.(origin_request).(problem_type) =
   tInd split_record_ind split_record_instance split_record_arguments;
 split_record_own_shape : parent.(request_origin).(origin_type) =
   tInd split_record_ind split_record_own_instance split_record_own_arguments;
 split_record_declared : declared_constructor Σ (split_record_ind,0)
   split_record_block split_record_body split_record_constructor;
 split_record_eta : eta_record split_record_body = true
}.

Definition template_split_record_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_record_frame parent).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tInd ind inst args => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tInd ind' inst' args' => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ind' ind) eqn:family; [|exact None].
 apply ReflectEq.eqb_eq in family. subst ind'.
 destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
 destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact None].
 destruct (eta_record id) eqn:record; [|exact None].
 assert (declared : declared_constructor Σ (ind,0) md id cd).
 { split; [|exact ctor]. apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 exact (Some {| split_record_type_shape := shape; split_record_own_shape := own_shape;
   split_record_declared := declared; split_record_eta := record |}).
Defined.

Theorem template_split_record_frame_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 `{backend : template_split_backend declarations (template_universes Σ)}
 (translated : template_environment_view Σ declarations)
 (parent : origin_view_problem (Σ := Σ)) (frame : template_split_record_frame parent)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T -> is_relevant typing Σ Γ T ->
   graph (@template_split_body declarations (template_universes Σ) backend)
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct frame. eapply template_split_record_agreement; eassumption.
Qed.
End TemplateConversionTwoContextsRecords.

(** * [TemplateConversionTwoContextsShortcuts] *)
Module TemplateConversionTwoContextsShortcuts.
Arguments existT {A P}.
(** Successful structural shortcuts agree with declarative conversion
    before any recursive certificate is selected. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.

Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionPartial TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness TemplateConversionSplitNeutrals.TemplateConversionShortcutStructure TemplateConversionSplitNeutrals.TemplateConversionShortcutSoundness TemplateConversionOrigins.TemplateConversionTypeOrigins PCUICSafeConversionView PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Equations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Local Abbreviation universes := (template_universes Σ).

(** Two types with equal erasures are Chain related: both are deeply
    normalized and the erasure determinism of their type forms gives a
    strict agreement, which the computational comparison turns into a Chain. *)
Lemma erased_type_chain {Γ X Y sX sY} :
 PCUICEraseAnnotations.erase_annotations X = PCUICEraseAnnotations.erase_annotations Y ->
 Σ ;;; Γ |- X : tSort sX -> Σ ;;; Γ |- Y : tSort sY -> PCUICConversionChain.Chain Σ Γ X Y.
Proof.
 intros erased tX tY.
 pose proof (hSX := type_Sort Σ Γ sX (typing_wf_local tX) (PCUICWfUniverses.typing_wf_sort wfΣ tX)).
 pose proof (hSY := type_Sort Σ Γ sY (typing_wf_local tY) (PCUICWfUniverses.typing_wf_sort wfΣ tY)).
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ hNorm Γ X (tSort sX) (Sort.super sX) tX hSX) as [mX [nX dX]].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ hNorm Γ Y (tSort sY) (Sort.super sY) tY hSY) as [mY [nY dY]].
 pose proof (cX := PCUICCertifiedNormalComputation.certified_deep_derivation_computation wfΣ hNorm hInj hHeads hComparison
   (TypingCertificates.nj_type Γ X nX sX) (PCUICNormalComplete.deep_normal_sort_type wfΣ dX)).
 pose proof (cY := PCUICCertifiedNormalComputation.certified_deep_derivation_computation wfΣ hNorm hInj hHeads hComparison
   (TypingCertificates.nj_type Γ Y nY sY) (PCUICNormalComplete.deep_normal_sort_type wfΣ dY)).
 cbn in cX, cY.
 pose proof (mv := (PCUICNormalSound.normal_ctx_move_refl (typing_wf_local tX), eq_refl)
   : PCUICErasureNormalDeterminism.erasure_move (Σ := Σ) Γ Γ).
 pose proof (el := PCUICErasureNormalDeterminism.erasure_normal_determinism wfΣ hNorm hInj hComparison _ cX
   Γ Y nY sY sX sY mv erased tX tY (inl cY)).
 exact (PCUICErasureNormalDeterminism.computational_type_el_chain wfΣ hNorm hInj hComparison mv.1 tX tY cX cY el).
Qed.

(** An erased join between two types gives a Chain between them. *)
Lemma erased_join_type_chain {Γ X Y sX sY} :
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ X Y ->
 Σ ;;; Γ |- X : tSort sX -> Σ ;;; Γ |- Y : tSort sY -> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥.
Proof.
 intros join tX tY.
 destruct (join _ _ tX tY) as [[X' [Y' [cX [cY e]]]]].
 pose proof (tX' := (PCUICAnnotatedCumulTyping.conv_typing wfΣ _  _ _ _ cX).2).
 pose proof (tY' := (PCUICAnnotatedCumulTyping.conv_typing wfΣ _  _ _ _ cY).2).
 pose proof (mid := erased_type_chain e tX' tY').
 pose proof (back := PCUICConversionChain.chain_sym
   (PCUICConversionChain.chain_cons (sY; cY) (PCUICConversionChain.chain_nil _ _ _))).
 sq. exact (PCUICConversionChain.chain_cons (sX; cX) (PCUICConversionChain.chain_trans mid back)).
Qed.

Lemma template_split_shortcut_value_agreement (p : origin_view_problem (Σ := Σ))
 (accepted : template_partial_shortcut (trans p.(origin_request).(problem_left))
   (trans p.(origin_request).(problem_right)) = true) :
 template_split_value_agreement declarations p.
Proof.
 exists true. split.
 - apply template_backend_compare_shortcut. exact accepted.
 - split; [intro yes|reflexivity].
   destruct p.(origin_request).(problem_left_typed) as [left].
   destruct p.(origin_request).(problem_right_typed) as [right].
   exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
     wfΣ hInj hHeads hNorm hComparison
     (template_partial_shortcut_sound wfΣ hInj hNorm _ _ _ _ accepted) left right
     (PCUICConversionChain.chain_nil _ _ _)).
Qed.

(** The context free shape of a stuck term: a stuck head (a variable, a
    constant, a match or a recursive block) under projections and
    applications.  Every weak head neutral term has it, in any context. *)
Fixpoint template_stuck_shape (t : term) : bool :=
 match t with
 | tRel _ | tConst _ _ | tCase _ _ _ _ | tFix _ _ | tCoFix _ _ => true
 | tProj _ _ _ _ c => template_stuck_shape c
 | tApp _ _ _ _ _ f _ => template_stuck_shape f
 | _ => false
 end.

Lemma template_stuck_shape_mkApps f args :
 template_stuck_shape (mkApps f args) = template_stuck_shape f.
Proof. induction args in f |- *; [reflexivity|]. cbn [mkApps]. rw IHargs. reflexivity. Qed.

Definition template_whne_shape_property (j : TypingCertificates.normalization_judgment) : Prop :=
 match j with
 | TypingCertificates.nj_whne _ t => template_stuck_shape t = true
 | _ => True
 end.

Lemma template_whne_stuck_shape_gen {j} (h : TypingCertificates.certified_derivation Σ j) :
 template_whne_shape_property j.
Proof.
 induction h; cbn [template_whne_shape_property template_stuck_shape] in *; try exact I;
   try reflexivity; try assumption; rw template_stuck_shape_mkApps; reflexivity.
Qed.

Lemma template_neutral_stuck_shape {Γ t n A s} :
 TypingCertificates.deep_neutral Σ Γ t n A s -> template_stuck_shape t = true.
Proof.
 intro h. exact (template_whne_stuck_shape_gen
   (PCUICNormalComplete.normal_derivation_neutral_whne wfΣ h)).
Qed.

Lemma template_stuck_source_surface_step t :
 template_stuck_shape t = true ->
 TemplateConversionSimulations.TemplateConversionReduction.template_source_surface_step t = None.
Proof.
 induction t; cbn [template_stuck_shape]; intro stuck; try discriminate stuck; try reflexivity.
 cbn [TemplateConversionSimulations.TemplateConversionReduction.template_source_surface_step].
 destruct t3; cbn [template_stuck_shape] in stuck; try discriminate stuck;
   cbn [TemplateConversionSimulations.TemplateConversionReduction.source_surface_core];
   rw (IHt3 stuck); reflexivity.
Qed.

Lemma template_stuck_surface_step t :
 template_stuck_shape t = true -> template_surface_step (trans t) = None.
Proof.
 intro stuck. rw TemplateConversionSimulations.TemplateConversionReduction.template_surface_step_trans.
 now rw (template_stuck_source_surface_step t stuck).
Qed.

(** Between stuck terms, the shortcut accepts only identical translations
    or by its structural comparison. *)
Lemma template_stuck_shortcut_cases t u :
 template_stuck_shape t = true -> template_stuck_shape u = true ->
 template_partial_shortcut (trans t) (trans u) = true ->
 trans t = trans u \/ template_partial_structure (trans t) (trans u) = true.
Proof.
 intros stuckL stuckR accepted.
 rw template_partial_shortcut_structure in accepted. unfold template_partial_probe in accepted.
 destruct (TemplateSyntaxEquality.eqb_template_term (trans t) (trans u)) eqn:identical.
 - left. apply (@ReflectEq.eqb_eq Ast.term TemplateSyntaxEquality.template_term_reflect) in identical. exact identical.
 - right. rw (template_stuck_surface_step t stuckL) (template_stuck_surface_step u stuckR) in accepted.
   exact accepted.
Qed.

Lemma template_partial_structure_application_refl h xs :
 template_partial_structure (Ast.tApp h xs) (Ast.tApp h xs) = true.
Proof.
 cbn [template_partial_structure]. rw template_partial_shortcut_reflexive.
 cbn. rw TemplateSyntaxEquality.lazy_forallb2_forallb2.
 induction xs as [|x xs ih]; [reflexivity|]. cbn. now rw template_partial_shortcut_reflexive ih.
Qed.

Lemma template_partial_structure_trans_application_refl na sA sB A B f a :
 template_partial_structure (trans (tApp na sA sB A B f a)) (trans (tApp na sA sB A B f a)) = true.
Proof.
 change (template_partial_structure (Ast.mkApps (trans f) [trans a]) (Ast.mkApps (trans f) [trans a]) = true).
 destruct (trans f); apply template_partial_structure_application_refl.
Qed.

(** Two stuck heads with equal translations, typed in one context, have
    Chain related types: their head types are read off their stored data,
    which has equal erasures, and are compared by erasure in that context. *)
Lemma template_stuck_head_types_chain {Γ t u T U} :
 match t with tRel _ | tConst _ _ | tCase _ _ _ _ | tFix _ _ | tCoFix _ _ => True | _ => False end ->
 template_stuck_shape u = true -> PCUICEraseAnnotations.erase_annotations t = PCUICEraseAnnotations.erase_annotations u ->
 Σ ;;; Γ |- t : T -> Σ ;;; Γ |- u : U -> PCUICConversionChain.Chain Σ Γ T U.
Proof.
 intros head stuck erased left right.
 assert (heads : forall H H', PCUICAnnotatedTypingUnique.head_type Σ Γ t H ->
   PCUICAnnotatedTypingUnique.head_type Σ Γ u H' -> PCUICEraseAnnotations.erase_annotations H = PCUICEraseAnnotations.erase_annotations H' ->
   PCUICConversionChain.Chain Σ Γ T U).
 { intros H H' hH hH' eH.
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain left) as [H0 [hH0 chL]].
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain right) as [H0' [hH0' chR]].
   pose proof (PCUICAnnotatedTypingUnique.head_type_unique wfΣ hH hH0) as e0.
   pose proof (PCUICAnnotatedTypingUnique.head_type_unique wfΣ hH' hH0') as e0'.
   subst H0 H0'.
   pose proof (tH := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym chL) left).
   pose proof (tH' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym chR) right).
   destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) tH) as [s sH].
   destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) tH') as [s' sH'].
   exact (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym chL)
     (PCUICConversionChain.chain_trans (erased_type_chain eH sH sH') chR)). }
 destruct t; try contradiction; destruct u; cbn [template_stuck_shape] in stuck;
   try discriminate stuck; cbn [PCUICEraseAnnotations.erase_annotations] in erased;
   try discriminate erased.
 - injection erased as ->. exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left right).
 - injection erased as -> ->. exact (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ left right).
 - change (PCUICEraseAnnotations.erase_annotations (tCase indn p t brs) = PCUICEraseAnnotations.erase_annotations (tCase indn0 p0 u brs0)) in erased.
   rw !PCUICErasureSimulation.erase_case in erased.
   assert (eci : indn = indn0) by (injection erased; intros; assumption). subst indn0.
   assert (ep : PCUICErasureSimulation.erase_predicate p = PCUICErasureSimulation.erase_predicate p0)
     by (injection erased; intros; unfold PCUICErasureSimulation.erase_predicate; congruence).
   assert (ec : PCUICEraseAnnotations.erase_annotations t = PCUICEraseAnnotations.erase_annotations u)
     by (injection erased; intros; assumption).
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain left) as [Hl [hH _]].
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain right) as [Hr [hH' _]].
   apply (heads Hl Hr hH hH').
   depelim hH. depelim hH'.
   destruct (PCUICGlobalEnv.declared_inductive_inj
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
     (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)) as [-> ->].
   subst indices indices0.
   pose proof (ectx := PCUICErasureNormalDeterminism.erase_case_predicate_context_congr
     indn.(ci_ind) mdecl idecl p p0 ep).
   destruct (PCUICErasureNormalDeterminism.erase_predicate_parts p p0 ep) as [_ [_ [ei _]]].
   unfold case_type. rw !PCUICErasureSimulation.erase_mkApps. f_equal.
   + exact (PCUICErasureNormalDeterminism.erase_case_motive_congr _ _ p p0 ectx ep).
   + apply PCUICErasureNormalDeterminism.erase_app_spine_congr; [exact ectx|].
     now rw !map_app /= ei ec.
 - injection erased as em ->.
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain left) as [Hl [hH _]].
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain right) as [Hr [hH' _]].
   apply (heads Hl Hr hH hH').
   depelim hH. depelim hH'.
   match goal with h : nth_error _ ?n = Some _ |- _ => apply (f_equal (fun l => option_map dtype (nth_error l n))) in em end.
   rw !nth_error_map e e0 in em. cbn in em. now injection em.
 - injection erased as em ->.
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain left) as [Hl [hH _]].
   destruct (PCUICAnnotatedTypingUnique.typing_head_chain right) as [Hr [hH' _]].
   apply (heads Hl Hr hH hH').
   depelim hH. depelim hH'.
   match goal with h : nth_error _ ?n = Some _ |- _ => apply (f_equal (fun l => option_map dtype (nth_error l n))) in em end.
   rw !nth_error_map e e0 in em. cbn in em. now injection em.
Qed.

Lemma template_stuck_equal_conversion {Γ t u} :
 match t with tRel _ | tConst _ _ | tCase _ _ _ _ | tFix _ _ | tCoFix _ _ => True | _ => False end ->
 template_stuck_shape u = true -> trans t = trans u ->
 TemplateConversionSimulations.TemplateConversionSpine.template_heterogeneous_conversion Σ Γ t u.
Proof.
 intros head stuck same T U left right.
 pose proof (erased := TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm t u Γ Γ T U same left right).
 exact (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_structural_coherence
   wfΣ hInj hHeads hNorm hComparison same left right
   (template_stuck_head_types_chain head stuck erased left right)).
Qed.

Lemma template_stuck_head_shortcut {Γ t u} :
 match t with tRel _ | tConst _ _ | tCase _ _ _ _ | tFix _ _ | tCoFix _ _ => True | _ => False end ->
 template_stuck_shape t = true -> template_stuck_shape u = true ->
 template_partial_shortcut (trans t) (trans u) = true ->
 TemplateConversionSimulations.TemplateConversionSpine.template_heterogeneous_conversion Σ Γ t u.
Proof.
 intros head stuckL stuckR accepted.
 destruct (template_stuck_shortcut_cases _ _ stuckL stuckR accepted) as [same|structural].
 { exact (template_stuck_equal_conversion head stuckR same). }
 pose proof (tags := template_partial_structure_tag _ _ structural).
 destruct t; try contradiction; destruct u; cbn [template_stuck_shape] in stuckR; try discriminate stuckR;
   cbn [trans] in tags;
   try rw (template_nonempty_mkApps_tag _ [_] ltac:(discriminate)) in tags;
   cbn [TemplateConversionSimulations.TemplateConversionSyntactic.template_syntactic_tag] in tags; try discriminate tags;
   cbn [trans template_partial_structure] in structural; try discriminate structural.
 - apply ReflectEq.eqb_eq in structural. subst. (eapply template_stuck_equal_conversion; [exact I|exact stuckR|reflexivity]).
 - apply andb_true_iff in structural as [e1 e2].
   apply ReflectEq.eqb_eq in e1. apply ReflectEq.eqb_eq in e2. subst.
   (eapply template_stuck_equal_conversion; [exact I|exact stuckR|reflexivity]).
Qed.

(** An accepted shortcut between two stuck terms is a conversion at the
    left type, whatever the contexts each side was certified in: the
    recursion follows the stuck spine, the arguments are compared at
    Chain related domains, and the stuck heads have equal translations. *)
Theorem template_stuck_shortcut_conversion t :
 forall u, template_stuck_shape t = true -> template_stuck_shape u = true ->
 template_partial_shortcut (trans t) (trans u) = true ->
 forall Γ, TemplateConversionSimulations.TemplateConversionSpine.template_heterogeneous_conversion Σ Γ t u.
Proof.
 induction t; intros other stuckL stuckR accepted Γ; cbn [template_stuck_shape] in stuckL;
   try discriminate stuckL;
   try solve [eapply template_stuck_head_shortcut; [exact I|reflexivity|exact stuckR|exact accepted]].
 - assert (structural : template_partial_structure (trans (tApp na sA sB t1 t2 t3 t4)) (trans other) = true).
   { destruct (template_stuck_shortcut_cases (tApp na sA sB t1 t2 t3 t4) other stuckL stuckR accepted)
       as [same|structural]; [|exact structural].
     rw -same. apply template_partial_structure_trans_application_refl. }
   pose proof (tags := template_partial_structure_tag _ _ structural).
   destruct other; cbn [template_stuck_shape] in stuckR; try discriminate stuckR;
     cbn [trans] in tags;
     rw (template_nonempty_mkApps_tag _ [_] ltac:(discriminate)) in tags;
     cbn [TemplateConversionSimulations.TemplateConversionSyntactic.template_syntactic_tag] in tags; try discriminate tags;
     try (rw (template_nonempty_mkApps_tag _ [_] ltac:(discriminate)) in tags; discriminate tags).
   rename other3 into g, other4 into b.
   destruct (template_partial_structure_last _ _ _ _
     (TemplateConversionSimulations.TemplateConversionReduction.template_flat_trans t3) (TemplateConversionSimulations.TemplateConversionReduction.template_flat_trans g) structural) as [functions arguments].
   intros T U left right.
   pose proof (hf := PCUICAnnotatedSpine.annotated_app_head left).
   pose proof (hg := PCUICAnnotatedSpine.annotated_app_head right).
   destruct (IHt3 g stuckL stuckR functions Γ _ _ hf hg) as [hc].
   destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hP].
   destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary (wfΣ := wfΣ) hg) as [r' hP'].
   pose proof (ch := PCUICNormalValueInjectivity.converted_types_chain wfΣ hc hf hg).
   destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj hP hP' ch) as [_ [_ domains]].
   destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erased_join_conversion
     wfΣ hInj hHeads hNorm hComparison
     (template_partial_shortcut_sound wfΣ hInj hNorm _ _ Γ Γ arguments)
     (PCUICAnnotatedSpine.annotated_app_argument left)
     (PCUICAnnotatedSpine.annotated_app_argument right) domains) as [ac].
   pose proof (converted := TemplateCheckCompleteness.reconstructed_application_conversion
     wfΣ hInj hNorm hc ac hg).
   apply sq. exact (PCUICNormalSound.conversion_retype wfΣ converted left).
 - assert (structural : template_partial_structure (trans (tProj p ui params s t)) (trans other) = true).
   { destruct (template_stuck_shortcut_cases (tProj p ui params s t) other stuckL stuckR accepted)
       as [same|structural]; [|exact structural].
     rw -same. cbn [trans template_partial_structure].
     rw template_partial_shortcut_reflexive (@ReflectEq.eqb_refl _ _ p). reflexivity. }
   pose proof (tags := template_partial_structure_tag _ _ structural).
   destruct other; cbn [template_stuck_shape] in stuckR; try discriminate stuckR;
     cbn [trans] in tags;
     try rw (template_nonempty_mkApps_tag _ [_] ltac:(discriminate)) in tags;
     cbn [TemplateConversionSimulations.TemplateConversionSyntactic.template_syntactic_tag] in tags; try discriminate tags.
   change (eqb p p0 && template_partial_shortcut (trans t) (trans other) = true) in structural.
   apply andb_true_iff in structural as [projections scrutinees].
   apply ReflectEq.eqb_eq in projections. subst p0.
   exact (TemplateConversionSimulations.TemplateConversionSyntactic.template_projection_heterogeneous_conversion
     wfΣ hInj hNorm (IHt _ stuckL stuckR scrutinees Γ)).
Qed.

Lemma template_split_shortcut_neutral_agreement Γ Δ t u
 (stuckL : template_stuck_shape t = true) (stuckR : template_stuck_shape u = true)
 (accepted : template_partial_shortcut (trans t) (trans u) = true) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 intro contexts. exists true. split.
 - apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
   change (orec_returns (@template_split_body declarations universes backend)
     (TemplateSplit.neutral_step declarations universes (trans_local Γ) (trans_local Δ)
       (trans t) (trans u)) (Some true)).
   unfold TemplateSplit.neutral_step. rw accepted.
   constructor.
 - split; [intro yes|discriminate].
   exact (template_stuck_shortcut_conversion t u stuckL stuckR accepted Γ).
Qed.

Lemma template_split_shortcut_type_agreement (p : template_type_origin (Σ := Σ))
 (accepted : template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left)) = true) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p.
Proof.
 exists true. split.
 - apply template_backend_compare_shortcut. exact accepted.
 - split; [intros _|intros _; reflexivity].
   destruct (template_type_origin_left p) as [left].
   destruct (template_type_origin_right_common wfΣ p) as [right].
   exact (erased_join_type_chain
     (template_partial_shortcut_sound wfΣ hInj hNorm _ _ _ _ accepted) left right).
Qed.
End Agreement.
End TemplateConversionTwoContextsShortcuts.

(** * [TemplateConversionTwoContextsMixedTypeValues] *)
Module TemplateConversionTwoContextsMixedTypeValues.
End TemplateConversionTwoContextsMixedTypeValues.

Export TemplateConversionTwoContextsBlockAgreement TemplateConversionTwoContextsCaseBranches TemplateConversionTwoContextsGlobalAgreement TemplateConversionTwoContextsLocalModel TemplateConversionTwoContextsNeutralValues TemplateConversionTwoContextsConstructors TemplateConversionTwoContextsCaseScrutinees TemplateConversionTwoContextsTelescopeArguments TemplateConversionTwoContextsInductiveTypes TemplateConversionTwoContextsTypeValues TemplateConversionTwoContextsMixedTypes TemplateConversionTwoContextsTypeReduction TemplateConversionTwoContextsValueEndpoints TemplateConversionTwoContextsRecords TemplateConversionTwoContextsShortcuts TemplateConversionTwoContextsMixedTypeValues.
