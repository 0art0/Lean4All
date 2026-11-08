(* Distributed under the terms of the MIT license. *)
(** Typed conversion in environments containing pending arity signatures.
    The shared comparison induction is instantiated with staged head progress;
    pending declarations never acquire constructor or elimination metadata. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTotality TemplateConversionSplitInferred
  TemplateConversionBackend TemplateConversionEnvironmentModel TemplateStagedReduction
  TemplateStagedHeadProgress TemplateStagedPrincipalReaders TemplateStagedReaders
  TemplateStagedConversion TemplateStagedEnvironment.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Import utils config BasicAst Universes Reflect PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete
  PCUICNormalSound PCUICToTemplate TemplateConversion TemplateConversionPartial
  TemplateConversionPartialProofs.TemplateConversionPartialOrder
  TemplateConversionOrigins.TemplateConversionTypeOrigins
  TemplateConversionComparisonRanks.TemplateConversionNeutralProgress TemplateConversionTwoContexts
  TemplateConversionSplitValues.TemplateConversionTwoContextsFunctionAgreement
  TemplateConversionSplitTypes.TemplateConversionTwoContextsRecords
  TemplateConversionSplitTypes.TemplateConversionTwoContextsConstructors
  TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypes
  TemplateConversionSplitTypes.TemplateConversionTwoContextsNeutralValues
  TemplateConversionSplitValues.TemplateConversionTwoContextsValueReduction
  TemplateConversionSplitValues.TemplateConversionTwoContextsEtaCoverage
  TemplateConversionSplitValues.TemplateConversionTwoContextsConstructorMismatch
  TemplateConversionSplitValues.TemplateConversionTwoContextsCofixAgreement
  TemplateConversionSplitValues.TemplateConversionTwoContextsCofixSpines
  TemplateConversionSplitValues.TemplateConversionTwoContextsOpaqueValues
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsAppliedMismatch
  TemplateSyntaxEquality
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralMismatch
  PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties
  PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison Equations ssreflect
  Logic.Eqdep_dec PCUICSize TemplateConversionHeadRanks.TemplateConversionRank
  TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder
  TemplateConversionPrincipalReaders.TemplateConversionPrincipalReaderOrder
  TemplateConversionPrincipalReaders.TemplateConversionCertifiedReader PCUICCertifiedComparisonOrder
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsReader PartialFixpointGraph
  TemplateConversionVerdicts.TemplateConversionLocalModel
  TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel
  TemplateConversionOrigins.TemplateConversionTwoContextsGraph
  TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress
  TemplateConversionPartialProofs.TemplateConversionPartialTypes
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement
  TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeValues
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsNeutralAgreement
  TemplateConversionSplitNeutrals.TemplateConversionTwoContextsApplications
  TemplateConversionSplitValues.TemplateConversionTwoContextsOrdinarySpines
  TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness
  TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts
  TemplateConversionSplitValues.TemplateConversionTwoContextsFixAgreement
  TemplateConversionSplitValues.TemplateConversionTwoContextsRecursiveSpines
  TemplateConversionSplitTypes.TemplateConversionTwoContextsMixedTypeValues
  TemplateConversionSplitTypes.TemplateConversionTwoContextsTypeReduction
  TemplateConversionSplitValues.TemplateConversionTwoContextsCases
  TemplateConversionSplitValues.TemplateConversionTwoContextsNeutralCoverage
  TemplateConversionSplitValues.TemplateConversionTwoContextsValueTypeReduction
  TemplateConversionSplitValues.TemplateConversionTwoContextsFunctionReduction
  TemplateConversionTwoContextsValueCoverage Partial PFix Lia TemplateConversionTwoContextsJoint
  Util PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses PCUICAlphaAdmissible
  PCUICAnnotatedSpine PCUICContextSubst PCUICClosedTyp PCUICLiftSubst PCUICSubstitution PCUICCtxInst
  PCUICTelescopeWf PCUICComputationalNormalSound
  TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts
  TemplateConversionFoundations.TemplateConversionBlock
  TemplateConversionHeadRanks.TemplateConversionReaderPlan
  TemplateConversionFoundations.TemplateConversionInferenceSoundness
  TemplateConversionFoundations.TemplateConversionEnvironment
  TemplateConversionSimulations.TemplateConversionGlobalSoundness
  TemplateConversionSimulations.TemplateConversionSyntactic
  TemplateConversionFoundations.TemplateConversionVariables
  TemplateConversionFoundations.TemplateConversionCase
  TemplateConversionSimulations.TemplateConversionProjection
  TemplateConversionSimulations.TemplateConversionTelescope
  TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress
  TemplateConversionPartialProofs.TemplateConversionPartialReduction
  TemplateConversionPartialProofs.TemplateConversionPartialGraph
  TemplateConversionTwoContextsTotal ssrbool PCUICContextConversionTyp
  TemplateConversionTwoContextsReaderTotal.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.
Module C := TypingCertificates.

Definition isconv_template_staged ds universes Γ A s t u : partial (option bool) :=
  staged_split_run ds universes (split_compare Γ A s Γ A s t u).

(** The staged pipeline is the shared one over the staged runner. *)
Definition infer_template_conversion_staged ds universes Γ t u : partial (option bool) :=
 infer_template_conversion_with (staged_split_run ds universes) Γ t u.


Section Totality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Local Abbreviation universes := (template_universes Σ).
Let declarations := staged_completed_view ds.
Local Instance staged_backend : template_split_backend declarations universes :=
  staged_split_backend ds universes.
Local Instance staged_reader : template_split_source_reader Σ declarations universes staged_backend :=
  staged_source_reader wfΣ ds translated universes.
Let environment := staged_environment_view wfΣ ds translated.
Let head_rule := staged_head_body wfΣ hInj hHeads hNorm hComparison ds translated
  (model := template_split_local_model declarations universes).
Let joint := template_split_joint_induction wfΣ hInj hHeads hNorm hComparison environment head_rule.
Let body := staged_split_step ds universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Theorem staged_value_total (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (origin_forest_supported_value (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) parent value)
   as [[forest represented]].
 apply (template_split_joint_value wfΣ hInj hHeads hNorm hComparison parent value).
 apply (joint
   (principal_core (partial_comparison (simulation_value parent)))).
 apply sq. exists (forest,0). split; [exact represented|reflexivity].
Qed.

Theorem isconv_template_staged_total {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (staged_value_total (origin_own_request problem) eq_refl) as [answer [computed agrees]].
 exists answer. split; [|exact agrees].
 apply staged_split_graph_value. exact computed.
Qed.

Corollary isconv_template_staged_defined {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u)).
Proof.
 destruct (isconv_template_staged_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.

(** No certificate is constructed by this checker at runtime. Logical deep
    normalization supplies accessibility; the returned boolean is precisely
    the certified checker's verdict. *)
Theorem isconv_template_staged_certified_agreement {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦
 Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)).
Proof.
 destruct (isconv_template_staged_total left right sorted) as [answer [computed agrees]].
 destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)
   as [accepted|error rejected]; cbn.
 - assert (same : answer = true) by (apply agrees; exact accepted). now rw -same.
 - destruct answer; [|exact computed]. exfalso. apply rejected, agrees. reflexivity.
Qed.

Corollary isconv_template_staged_iff {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 (isconv_template_staged ds universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some true) <->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (isconv_template_staged_total left right sorted) as [answer [computed agrees]].
 split.
 - intro accepted. destruct computed as [terminates result], accepted as [_ accepts].
   apply agrees. specialize (result terminates). specialize (accepts terminates). congruence.
 - intro converted. pose proof (proj2 agrees converted) as same. now rw same in computed.
Qed.
Theorem staged_type_head_total Γ A s (sorted : typing Σ Γ A (tSort s)) :
 {H : term & cumulSpec0 typing Σ Γ Conv A H (tSort s) * C.whnf Σ Γ H *
   graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans H))}.
Proof. exact (template_backend_type_head_total wfΣ hInj hHeads hNorm hComparison environment head_rule Γ A s sorted). Qed.

Definition staged_structural_reader_complete Γ t : Type :=
 {X : term & typing Σ Γ t X * graph body
   (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}.

Lemma staged_structural_reader_immediate Γ t
 (immediate : template_partial_immediate_reader (trans t))
 (shared : template_split_shared_request (split_local (request_infer (trans_local Γ) (trans t))) = true)
 (reader : template_immediate_complete Σ declarations Γ t) : staged_structural_reader_complete Γ t.
Proof.
 destruct reader as [X [typed computed]]. exists X. split; [exact typed|].
 exact (template_split_immediate_inference declarations universes _ _ _ immediate shared computed).
Qed.

Lemma staged_structural_prim_reader_total Γ p A
 (typed : typing Σ Γ (tPrim p) A) : staged_structural_reader_complete Γ (tPrim p).
Proof.
 destruct (inversion_tPrim typed) as (c & cd & wfΓ & hc & hd & hinv & hyps).
 exists (prim_type p c). split; [exact (type_Prim _ _ _ _ _ wfΓ hc hd hinv hyps)|].
 unfold primitive_constant in hc.
 destruct p as [tag m]; destruct m as [i|fl|st|a]; cbn in hc.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tInt i)) (Some (trans (prim_type (primInt; primIntModel i) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tFloat fl)) (Some (trans (prim_type (primFloat; primFloatModel fl) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tString st)) (Some (trans (prim_type (primString; primStringModel st) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn [trans option_map]. constructor.
 - apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
   change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type)))) (Some (trans (prim_type (primArray; primArrayModel a) c)))).
   cbn [TemplatePartial.p_infer_step]. try rw template_universes_retroknowledge. rw hc.
   simp prim_type. cbn zeta. cbn [trans option_map]. constructor.
Qed.

Lemma staged_structural_inductive_reader_total Γ ind inst args A
 (typed : typing Σ Γ (tInd ind inst args) A) : staged_structural_reader_complete Γ (tInd ind inst args).
Proof.
 destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent) as [telescopeWf sortWf].
 pose proof (bodySorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
   (subst_instance inst id.(ind_sort)) telescopeWf sortWf).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_source_telescope_typed wfΣ Γ _ _ _ args instances aritySorted)
   as [X [types computed]].
 change (cumulSpec0 typing Σ Γ Conv X (tSort (subst_instance inst id.(ind_sort)))
   (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
 assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Conv; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|now apply cumul_Sym].
 - cbn [trans]. eapply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApps declarations universes
     (model := template_backend_local_model declarations universes (backend := staged_backend))).
   + eapply template_view_inductive_reader. exact declared.
   + rw (template_inductive_arity wfΣ declared).
     pose proof (applied := template_generic_apply_telescope declarations universes
       (model := template_split_local_model declarations universes)
       (List.rev (ind_telescope md id inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

Lemma staged_structural_constructor_reader_total Γ ind k inst args A
 (typed : typing Σ Γ (tConstruct ind k inst args) A) : staged_structural_reader_complete Γ (tConstruct ind k inst args).
Proof.
 destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
 pose proof (bodySorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_source_telescope_typed wfΣ Γ _ _ _ args instances aritySorted)
   as [X [types computed]].
 rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
 assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Conv; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|now apply cumul_Sym].
 - cbn [trans]. eapply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApps declarations universes
     (model := template_backend_local_model declarations universes (backend := staged_backend))).
   + exact (template_backend_constructor_reader wfΣ declarations environment universes _ _ _ _ _ _ _ declared consistent).
   + rw (template_constructor_arity wfΣ declared).
     pose proof (applied := template_generic_apply_telescope declarations universes
       (model := template_split_local_model declarations universes)
       (List.rev (cstr_telescope ind md cd inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

(** Inference recurses only into source subterms. The normalization calls
    needed to expose their inferred types have already been proved total. *)

Lemma staged_leaves Γ t T (typed : typing Σ Γ t T) (leaf : template_split_leaf t) :
 staged_structural_reader_complete Γ t.
Proof.
 destruct t as [i|ident|i es|s|s s' A|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|defs k|defs k|prim]; try contradiction.
 - destruct (inversion_tConst typed) as [cb [wfΓ [declared consistent]]].
   exists (subst_instance inst cb.(cst_type)). split.
   + eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor.
   + exact (template_split_infer_source_constant environment universes _ _ _ _ declared).
 - exact (staged_structural_inductive_reader_total _ _ _ _ _ typed).
 - exact (staged_structural_constructor_reader_total _ _ _ _ _ _ typed).
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
   exists (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c). split.
   + exact (template_source_head_typing wfΣ typed
       (head_Case Σ Γ ci p c brs p.(pindices) md id declared eq_refl)).
   + exact (staged_principal_case_reader wfΣ ds translated universes (local_model := template_split_local_model declarations universes) Γ ci p c brs md id T declared typed).
 - exact (staged_structural_prim_reader_total _ _ _ typed).
Qed.

(** The structural readers of the staged checker, elaborating at every type
    between the inferred and the assigned one. *)
Theorem staged_reader_full_total t Γ T (typed : typing Σ Γ t T) :
 template_backend_reader_full (backend := staged_backend) Γ t T.
Proof. exact (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves t Γ T typed). Qed.

Theorem staged_reader_total t Γ T (typed : typing Σ Γ t T) :
 template_backend_reader_complete (backend := staged_backend) Γ t T.
Proof. exact (template_backend_reader_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves t Γ T typed). Qed.

Theorem staged_sort_total {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 template_backend_sort_complete (backend := staged_backend) Γ A s.
Proof. exact (template_backend_sort_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves typed). Qed.

Theorem infer_template_conversion_staged_total {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves
   (fun Γ t u A s left right sorted => isconv_template_staged_total left right sorted) left right sorted).
Qed.

Theorem infer_template_conversion_staged_types {Γ X Y a b}
 (hX : typing Σ Γ X (tSort a)) (hY : typing Σ Γ Y (tSort b)) :
 exists answer,
 infer_template_conversion_staged ds universes (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
 (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥).
Proof.
 exact (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison environment head_rule staged_leaves
   (fun Γ t u A s left right sorted => isconv_template_staged_total left right sorted) hX hY).
Qed.

Corollary infer_template_conversion_staged_defined {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u)).
Proof.
 destruct (infer_template_conversion_staged_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.

Theorem infer_template_conversion_staged_certified_agreement {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦
 Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)).
Proof.
 destruct (infer_template_conversion_staged_total left right sorted) as [answer [computed agrees]].
 destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison) left right sorted)
   as [accepted|error rejected]; cbn.
 - assert (same : answer = true) by (apply agrees; exact accepted). now rw -same.
 - destruct answer; [|exact computed]. exfalso. apply rejected, agrees. reflexivity.
Qed.

Corollary infer_template_conversion_staged_iff {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 (infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦ Some true) <->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (infer_template_conversion_staged_total left right sorted) as [answer [computed agrees]].
 split.
 - intro accepted. destruct computed as [terminates result], accepted as [_ accepts].
   apply agrees. specialize (result terminates). specialize (accepts terminates). congruence.
 - intro converted. pose proof (proj2 agrees converted) as same. now rw same in computed.
Qed.
Theorem staged_cumul_complete {Γ X A sX sA}
 (hX : typing Σ Γ X (tSort sX)) (hA : typing Σ Γ A (tSort sA)) (r : PCUICArityRaise.Raise Σ Γ X A) :
 exists plan, TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans X) (trans A) ↦ Some (Some plan).
Proof.
 exact (template_backend_cumul_complete wfΣ hInj hHeads hNorm hComparison environment head_rule
   Γ X A sX sA hX hA r).
Qed.

Theorem staged_cumul_total {Γ X A sX sA}
 (hX : typing Σ Γ X (tSort sX)) (hA : typing Σ Γ A (tSort sA)) :
 exists r, TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans X) (trans A) ↦ Some r.
Proof.
 exact (template_backend_cumul_total wfΣ hInj hHeads hNorm hComparison environment head_rule
   Γ X A sX sA hX hA).
Qed.

Theorem staged_cumul_sound {Γ B A sB sA plan}
 (hB : typing Σ Γ B (tSort sB)) (hA : typing Σ Γ A (tSort sA))
 (run : TemplateConversionCumul.template_backend_cumul declarations universes
   (trans_local Γ) (trans B) (trans A) ↦ Some (Some plan)) :
 TemplateConversionCumulSound.cumul_sound (Σ := Σ) Γ B A plan.
Proof.
 exact (template_backend_cumul_sound wfΣ hInj hHeads hNorm hComparison environment head_rule hB hA run).
Qed.
End Totality.
