(* Distributed under the terms of the MIT license. *)
(** Typed conversion in environments containing pending arity signatures.
    The shared comparison induction is instantiated with staged head progress;
    pending declarations never acquire constructor or elimination metadata. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTotality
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

Definition infer_template_conversion_staged ds universes Γ t u : partial (option bool) :=
 let run := staged_split_run ds universes in
 p_bind (run (split_local (request_infer Γ t))) (fun inferred =>
 match inferred with
 | None => p_ret None
 | Some A => p_bind (run (split_local (request_sort Γ A))) (fun sorted =>
   match sorted with
   | None => p_ret None
   | Some s => p_bind (run (split_local (request_infer Γ u))) (fun inferred' =>
     match inferred' with
     | None => p_ret None
     | Some B => p_bind (run (split_local (request_sort Γ B))) (fun sorted' =>
       match sorted' with
       | None => p_ret None
       | Some r => p_bind (run (split_compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
           Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B)) (fun agreement =>
         match agreement with
         | Some true => run (split_compare Γ A s Γ B r t u)
         | _ => p_ret agreement
         end)
       end)
     end)
   end)
 end).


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
Proof.
 pose (query := template_query_of_typing wfΣ hNorm Γ A s sorted).
 pose (task := {| head_task_end := query.(query_head); head_task_red := template_query_steps query;
   head_task_stop := template_query_head_normal query |}).
 assert (supported : ∥ {evidence & template_principal_represents
   (principal_core (partial_evaluation (task_head Γ A task))) evidence} ∥).
 { apply sq. exists (template_task_forest (task_head Γ A task), template_task_syntax (task_head Γ A task)). reflexivity. }
 pose proof (joint
   (principal_core (partial_evaluation (task_head Γ A task))) supported) as progress.
 exists query.(query_head). split; [split|].
 - exact (template_query_conversion query).
 - exact (template_query_head_normal query).
 - exact (progress _ sorted).
Qed.

Lemma staged_structural_sort_read Γ A X s
 (read : graph body (split_local (request_infer Γ A)) (Some X))
 (exposed : graph body (split_local (request_whnf Γ X)) (Some (Ast.tSort s))) :
 graph body (split_local (request_sort Γ A)) (Some s).
Proof.
 apply (orec_returns_graph body (split_local (request_sort Γ A))). template_split_unfold staged_backend.
 change (exec (TemplatePartial.step declarations universes (request_sort Γ A)) (Some s)).
 cbn [TemplatePartial.step].
 eapply (template_backend_import_action_bind declarations universes (backend := staged_backend)); [apply (template_backend_import_infer declarations universes (backend := staged_backend)); exact read|].
 eapply (template_backend_import_action_bind declarations universes (backend := staged_backend)); [apply (template_backend_import_head declarations universes (backend := staged_backend)); exact exposed|constructor].
Qed.

Definition staged_structural_reader_complete Γ t : Type :=
 {X : term & typing Σ Γ t X * graph body
   (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}.
Definition staged_structural_sort_complete Γ A : Type :=
 {s : sort & typing Σ Γ A (tSort s) * graph body
   (split_local (request_sort (trans_local Γ) (trans A))) (Some s)}.

Lemma staged_structural_reader_sort {Γ A s} (typed : typing Σ Γ A (tSort s))
 (reader : staged_structural_reader_complete Γ A) : staged_structural_sort_complete Γ A.
Proof.
 destruct reader as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (staged_type_head_total _ _ _ sortedX) as [H [[converted normal] exposed]].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred
   (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
 pose proof (at_sx := conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedX).
 assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sx)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|now apply cumul_Sym|exact converted]. }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [target [shape sorts]]. subst H.
 exists target. split.
 - eapply type_Conv; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - exact (staged_structural_sort_read _ _ _ _ read exposed).
Qed.

Lemma staged_structural_reader_expose {Γ t A} (typed : typing Σ Γ t A)
 (reader : staged_structural_reader_complete Γ t) :
 {X : term & {H : term & {sx : sort &
   typing Σ Γ t X * typing Σ Γ X (tSort sx) *
   cumulSpec0 typing Σ Γ Conv X H (tSort sx) * C.whnf Σ Γ H *
   graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X))) (Some (trans H))}}}.
Proof.
 destruct reader as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (staged_type_head_total _ _ _ sortedX) as [H [[converted normal] exposed]].
 exists X, H, sx. exact (((((inferred, sortedX), converted), normal), read), exposed).
Qed.

Lemma staged_structural_reader_product {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B)) (reader : staged_structural_reader_complete Γ f) :
 {X : term & {na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
   typing Σ Γ f (tProd na' sa' sb' A' B') *
   graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X)))
     (Some (trans (tProd na' sa' sb' A' B')))}}}}}}.
Proof.
 destruct (staged_structural_reader_expose typed reader) as [X [H [sx [[[[[inferred sortedX] converted] normal] read] exposed]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) H (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B H sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [na' [sa' [sb' [A' [B' [shape rest]]]]]]. subst H.
 exists X, na', sa', sb', A', B'. split; [split; [|exact read]|exact exposed].
 eapply type_Conv; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma staged_structural_reader_inductive {Γ c ind u args}
 (typed : typing Σ Γ c (tInd ind u args)) (reader : staged_structural_reader_complete Γ c) :
 {X : term & {v : Instance.t & {bs : list term &
   typing Σ Γ c (tInd ind v bs) *
   graph body (split_local (request_infer (trans_local Γ) (trans c))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X))) (Some (trans (tInd ind v bs)))}}}.
Proof.
 destruct (staged_structural_reader_expose typed reader) as [X [H [sx [[[[[inferred sortedX] converted] normal] read] exposed]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u args) H (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u args H si sx si
   (C.dn_whnf_ind Σ Γ ind u args) normal sortedI (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [v [bs [md [id [shape rest]]]]]. subst H.
 exists X, v, bs. split; [split; [|exact read]|exact exposed].
 eapply type_Conv; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.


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
Theorem staged_structural_reader_total t : forall Γ A, typing Σ Γ t A -> staged_structural_reader_complete Γ t.
Proof.
 revert t. refine (well_founded_induction_type (well_founded_ltof term size) _ _).
 intros t ih Γ T typed. pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|defs k|defs k|prim]; try contradiction.
 - apply staged_structural_reader_immediate; [exact I|reflexivity|exact (template_rel_immediate_complete wfΣ declarations typed)].
 - apply staged_structural_reader_immediate; [exact I|reflexivity|exact (template_sort_immediate_complete wfΣ declarations typed)].
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [[same relevance]]]]]. cbn in same. subst sx.
   destruct (staged_structural_reader_sort domain (ih A ltac:(unfold ltof; cbn; lia) Γ _ domain))
     as [readA [typedA completeA]].
   destruct (staged_structural_reader_sort codomain (ih B ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ codomain))
     as [readB [typedB completeB]].
   exists (tSort (Sort.sort_of_product readA readB)). split.
   + exact (template_product_retyping wfΣ hInj hNorm domain relevance codomain typedA typedB).
   + apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
     change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tProd na sa sb A B))) (Some (trans (tSort (Sort.sort_of_product readA readB))))).
     cbn [trans TemplatePartial.p_infer_step].
     eapply (template_backend_import_action_bind declarations universes (backend := staged_backend)); [apply (template_backend_import_sort declarations universes (backend := staged_backend)); exact completeA|].
     eapply (template_backend_import_action_bind declarations universes (backend := staged_backend)).
     * apply (template_backend_import_sort declarations universes (backend := staged_backend)). rw -(trans_local_assumption na sa A Γ). exact completeB.
     * constructor.
 - destruct (inversion_tLambda typed) as [judge [cached typedBody]].
   destruct judge as [_ [sx [domain [[same relevance]]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ typedBody) as [X [inferred read]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   exists (tProd na sa sX A X). split.
   + exact (template_lambda_retyping wfΣ hInj hNorm domain relevance cached typedBody sortedX inferred).
   + apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
     change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tLambda na sa sb A B b))) (Some (trans (tProd na sa sX A X)))).
     cbn [trans TemplatePartial.p_infer_step TemplatePartial.action_map].
     eapply (template_backend_import_action_bind declarations universes (backend := staged_backend)).
     * apply (template_backend_import_infer declarations universes (backend := staged_backend)). rw -(trans_local_assumption na sa A Γ). exact read.
     * constructor.
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached typedBody]]].
   destruct judge as [value [sx [domain [[same relevance]]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vdef na sa a A) _ typedBody) as [X [inferred read]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   exists (subst0 [a] X). split.
   + exact (template_let_retyping wfΣ hInj hNorm domain relevance value cached typedBody sortedX inferred).
   + apply (orec_returns_graph body (split_local (request_infer _ _))). template_split_unfold staged_backend.
     change (exec (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tLetIn na sa a A b B))) (Some (trans (subst0 [a] X)))).
     cbn [trans TemplatePartial.p_infer_step TemplatePartial.action_map].
     eapply (template_backend_import_action_bind declarations universes (backend := staged_backend)).
     * apply (template_backend_import_infer declarations universes (backend := staged_backend)). rw -(trans_local_definition na sa a A Γ). exact read.
     * rw trans_subst. constructor.
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (staged_structural_reader_product function (ih f ltac:(unfold ltof; cbn; lia) Γ _ function))
     as [X [na' [sa' [sb' [A' [B' [[newFunction read] exposed]]]]]]].
   exists (subst0 [a] B'). split.
   + exact (template_application_retyping wfΣ hInj hNorm function argument newFunction).
   + cbn [trans]. rw trans_subst. exact (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApp declarations universes
     (model := template_backend_local_model declarations universes (backend := staged_backend))
     _ _ _ _ _ _ _ read exposed).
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
 - destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   destruct (staged_structural_reader_inductive scrutinee (ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee))
     as [X [v [args [[newScrutinee read] exposed]]]].
   destruct (template_projection_retyping wfΣ hInj typed declared newScrutinee) as [count inferred].
   exists (subst0 (c :: List.rev args) pd.(proj_type)@[v]). split; [exact inferred|].
   exact (TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress.template_generic_infer_projection environment universes
     (model := template_backend_local_model _ universes (backend := staged_backend))
     _ _ _ _ _ _ _ _ _ _ _ _ _ declared count read exposed).
 - apply staged_structural_reader_immediate; [exact I|reflexivity|exact (template_fix_immediate_complete wfΣ declarations typed)].
 - apply staged_structural_reader_immediate; [exact I|reflexivity|exact (template_cofix_immediate_complete wfΣ declarations typed)].
 - exact (staged_structural_prim_reader_total _ _ _ typed).
Qed.

Theorem staged_structural_sort_total {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 staged_structural_sort_complete Γ A.
Proof. exact (staged_structural_reader_sort typed (staged_structural_reader_total _ _ _ typed)). Qed.

Corollary staged_structural_reader_defined {Γ t A} (typed : ∥ typing Σ Γ t A ∥) :
 defined (staged_split_run ds universes (split_local (request_infer (trans_local Γ) (trans t)))).
Proof.
 destruct typed as [typed]. destruct (staged_structural_reader_total _ _ _ typed) as [X [inferred computed]].
 exact (proj1 (staged_split_graph_value ds universes _ _ computed)).
Qed.

Corollary staged_structural_sort_defined {Γ A s} (typed : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (staged_split_run ds universes (split_local (request_sort (trans_local Γ) (trans A)))).
Proof.
 destruct typed as [typed]. destruct (staged_structural_sort_total typed) as [r [inferred computed]].
 exact (proj1 (staged_split_graph_value ds universes _ _ computed)).
Qed.

Lemma staged_infer_entry Γ t u A B s r agreement result
 (left : graph body (split_local (request_infer Γ t)) (Some A))
 (left_sort : graph body (split_local (request_sort Γ A)) (Some s))
 (right : graph body (split_local (request_infer Γ u)) (Some B))
 (right_sort : graph body (split_local (request_sort Γ B)) (Some r))
 (types : graph body (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0) A B) (Some agreement))
 (continued : (if agreement then staged_split_run ds universes (split_compare Γ A s Γ B r t u)
   else p_ret (Some false)) ↦ result) :
 infer_template_conversion_staged ds universes Γ t u ↦ result.
Proof.
 unfold infer_template_conversion_staged.
 eapply hasdef_bind with (w := Some A); [apply staged_split_graph_value; exact left|].
 eapply hasdef_bind with (w := Some s); [apply staged_split_graph_value; exact left_sort|].
 eapply hasdef_bind with (w := Some B); [apply staged_split_graph_value; exact right|].
 eapply hasdef_bind with (w := Some r); [apply staged_split_graph_value; exact right_sort|].
 eapply hasdef_bind with (w := Some agreement); [apply staged_split_graph_value; exact types|].
 destruct agreement; exact continued.
Qed.

Lemma staged_types_total (parent : template_type_origin (Σ := Σ)) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_left) parent.(types_left_kind)) as [[left representedL]].
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hHeads) (sq hNorm) (sq hComparison)
   parent.(types_right) parent.(types_right_kind)) as [[right representedR]].
 apply (joint
   (principal_core (partial_comparison (simulation_types parent)))).
 apply sq. exists ([left;right],0). split; [|reflexivity].
 exists left, right. split; [reflexivity|]. exact (conj representedL representedR).
Qed.

(** The inferred type may retain lets or use different annotations. Its
    conversion to its original assigned type follows from typing uniqueness. *)
Theorem infer_template_conversion_staged_independent_total {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (staged_structural_reader_total t Γ A left)
   as [X [typedL readL]].
 destruct (staged_structural_reader_total u Γ B right)
   as [Y [typedR readR]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedL) as [sx sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [sy sortedY].
 destruct (staged_structural_sort_total sortedX) as [rX [ownX sortL]].
 destruct (staged_structural_sort_total sortedY) as [rY [ownY sortR]].
 pose proof (typesL := ComputationalSoundness.typing_types_comparison wfΣ left typedL sorted).
 assert (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Γ ∥).
 { exact (sq (EC.ctx_moves_refl (typing_wf_local left))). }
 pose (typeRequest := {| types_left := template_type_self wfΣ Γ X rX (sq ownX);
   types_right := template_type_self wfΣ Γ Y rY (sq ownY);
   types_left_sort := rX; types_right_sort := rY; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := contexts |}).
 pose proof (typeGraph := staged_types_total typeRequest).
 unfold template_split_type_agreement in typeGraph.
 destruct (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison typeRequest) as [yes|error no].
 - cbn [conversion_answer] in typeGraph. destruct yes as [typeConversion].
   change (cumulSpec0 typing Σ Γ Conv X Y (tSort rX)) in typeConversion.
   assert (typedCommon : typing Σ Γ u X).
   { eapply type_Conv; [exact typedR|exact ownX|now apply cumul_Sym]. }
   pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
     problem_type := X; problem_sort := rX; problem_kind := CompareValue;
     problem_left_typed := sq typedL; problem_right_typed := sq typedCommon; problem_type_sorted := sq ownX |}).
   pose (ownOrigin := @Build_view_problem_origin cf gc Σ problem Γ Y rY (sq typedR) (sq ownY) contexts
     (template_split_origin_sorts wfΣ hInj hNorm contexts (sq typedCommon) typedR ownX ownY)).
   pose (origin := {| origin_request := problem; request_origin := ownOrigin |}).
   destruct (staged_value_total origin eq_refl)
     as [answer [valueGraph agrees]].
   exists answer. split.
   + eapply staged_infer_entry with (agreement := true).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply staged_split_graph_value. exact valueGraph.
   + split.
     * intro accepted. destruct (proj1 agrees accepted) as [converted]. apply sq.
       exact (conv_retarget (wfΣ := wfΣ) converted left).
     * intros [converted]. apply agrees, sq.
       exact (conv_retarget (wfΣ := wfΣ) converted typedL).
 - cbn [conversion_answer] in typeGraph. exists false. split.
   + eapply staged_infer_entry with (agreement := false).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply hasdef_ret.
   + split; [discriminate|]. intros [converted]. exfalso. apply no, sq.
     pose proof (typedAtA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
     pose proof (typesR := ComputationalSoundness.typing_types_comparison wfΣ typedAtA typedR sorted).
     apply (conv_retarget (wfΣ := wfΣ) (A := tSort s) (B := tSort rX)); [|exact ownX].
     eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |exact typesR].
     exact (cumul_Sym typing Σ Γ Conv _ _ _ typesL).
Qed.

Theorem infer_template_conversion_staged_total {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof. exact (infer_template_conversion_staged_independent_total left right sorted). Qed.

Corollary infer_template_conversion_staged_defined {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u)).
Proof.
 destruct (infer_template_conversion_staged_independent_total left right sorted) as [answer [[terminates result] agrees]].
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

Corollary infer_template_conversion_staged_iff {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 (infer_template_conversion_staged ds universes (trans_local Γ) (trans t) (trans u) ↦ Some true) <->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (infer_template_conversion_staged_independent_total left right sorted) as [answer [computed agrees]].
 split.
 - intro accepted. destruct computed as [terminates result], accepted as [_ accepts].
   apply agrees. specialize (result terminates). specialize (accepts terminates). congruence.
 - intro converted. pose proof (proj2 agrees converted) as same. now rw same in computed.
Qed.
End Totality.
