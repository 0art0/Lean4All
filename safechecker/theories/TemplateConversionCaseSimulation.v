(* Distributed under the terms of the MIT license. *)
(** Typed simulation of direct Template case evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase
  PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionSingleton TemplateConversionComparison TemplateSyntaxEquality.


Section RelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.

Lemma template_constructor_case_arity {Γ ci md id cd br k inst args A}
 (constructor : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (npars : md.(ind_npars) = ci.(ci_npar))
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (typed : typing Σ Γ (tConstruct ci.(ci_ind) k inst args) A) :
 #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat.
Proof.
 pose proof (walk := ComputationalSoundness.constructor_telescope_typing wfΣ constructor typed).
 pose proof (sizes := ctx_inst_length walk).
 rw context_assumptions_rev /cstr_telescope context_assumptions_app
   !context_assumptions_subst_instance in sizes.
 destruct (on_declared_inductive (wfΣ := wfΣ) (proj1 constructor)) as [block body].
 pose proof (count := onNpars block).
 pose proof (branch_count := eq_context_upto_names_context_assumptions _ _ shape).
 rw cstr_branch_context_assumptions in branch_count. lia.
Qed.

Theorem template_case_relevant_head_origin_step {Γ ci p c brs T raw md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) :
 ∥ template_head_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
 rw template_whnf_case_next in read. fold trans in read.
 pose proof (read_original := read).
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 unfold template_case_step in read.
 rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) relevant in read.
 destruct (head (trans_local Γ) (trans c)) as [rawc|] eqn:read_c; [|discriminate].
 destruct (heads _ _ _ _ scrutinee read_c) as [[c' [erased converted]]].
 pose proof (scrutinee' := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (congruence := ComputationalSoundness.case_scrutinee_comparison_sound wfΣ typed
   (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
 pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ congruence).2).
 destruct (AstUtils.decompose_app rawc) as [h args] eqn:decomposed.
 destruct h; try discriminate read; try (injection read as <-; sq; exists (tCase ci p c' brs); split;
   [cbn [trans]; now rw erased|exact congruence]).
 destruct (eqb ind ci.(ci_ind)) eqn:family; [|discriminate].
 apply ReflectEq.eqb_eq in family. subst ind.
 assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tConstruct ci.(ci_ind) idx u, args)).
 { now rw erased. }
 destruct (template_trans_constructor_inv wfΣ hInj scrutinee' source_head)
   as [values [shape values_erased]]. subst c' args.
 destruct (universes.(template_instance_compare) u p.(puinst)) as [same|] eqn:instances; [|discriminate].
 destruct same; [|discriminate].
 rw nth_error_map in read.
 destruct (nth_error brs idx) as [br|] eqn:branch; [|discriminate].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map in read.
 destruct (nth_error id.(ind_ctors) idx) as [cd|] eqn:constructor; [|discriminate].
 destruct branches as [size branches].
 pose proof (branch_shape := (All2i_nth_error branches constructor branch).1).
 assert (npars : md.(ind_npars) = ci.(ci_npar)) by (destruct side; assumption).
 pose proof (arity := template_constructor_case_arity (conj declared constructor) npars branch_shape scrutinee').
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)) by (destruct side; assumption).
 rw (template_case_step_iota wfΣ translated universes head sort_of infer compare
   declared relevant constructor branch branch_shape consistent parameters arity instances
   ltac:(rw erased; exact read_c)) in read_original.
 pose proof (step := template_iota_reduction_sound wfΣ hInj declared relevant branch arity typed').
 assert (to_branch : cumulSpec0 typing Σ Γ Conv (tCase ci p c brs)
     (iota_red ci.(ci_npar) p values br) T).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
 exact (template_head_origin_continue wfΣ universes n heads typed to_branch read_original).
Qed.
End RelevantCase.

Section CaseConstraints.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_source_case_constraints {Γ ci p c brs T md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id) :
 D.normal_case_constraints Σ ci p p.(psort) md id.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
 destruct side. subst ps. constructor; assumption || reflexivity.
Qed.
End CaseConstraints.

Section SingletonHead.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_singleton_head_origin_step {Γ ci p c brs T raw}
 (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) :
 ∥ template_head_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
   d.(D.ic_declared) d.(D.ic_constraints) typed).
 destruct parts as [returned [scrutinee [side rest]]].
 destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
   as [rawmd [rawid [[block body] lookup]]].
 rw template_whnf_case_next in read. fold trans in read.
 unfold template_case_step in read.
 rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) d.(D.ic_relevance) in read.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ body) d.(D.ic_one_constructor)
   (f_equal (map template_erased_branch) d.(D.ic_one_branch))
   (template_singleton_permission d rawid body) in read.
 cbn [map] in read.
 destruct (infer (trans_local Γ) (trans c)) as [rawtype|] eqn:read_c; [|discriminate].
 destruct (head (trans_local Γ) rawtype) as [rawhead|] eqn:exposed; [|discriminate].
 destruct (AstUtils.decompose_app rawhead) as [h args] eqn:decomposed.
 destruct h; try discriminate.
 destruct (eqb ind ci.(ci_ind)) eqn:family; [|discriminate].
 apply ReflectEq.eqb_eq in family. subst ind.
 destruct (template_exposed_reader_origin wfΣ universes n heads readers scrutinee read_c exposed)
   as [[H [erased inferred]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sH sortedH].
 assert (source_head : AstUtils.decompose_app (trans H) = (Ast.tInd ci.(ci_ind) u, args)).
 { now rw erased. }
 destruct (template_trans_inductive_inv wfΣ hInj sortedH source_head)
   as [values [shape values_erased]]. subst H args.
 destruct (template_singleton_motive_from_exposed_head wfΣ d hInj hNorm typed inferred block body)
   as [R [motive left]].
 rw skipn_map motive in read.
 pose proof (parameters := template_case_parameters wfΣ d.(D.ic_declared) side).
 pose proof (consistent := D.ncc_instance _ _ _ _ _ _ d.(D.ic_constraints)).
 rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters d.(D.ic_branch_context))
   -(template_singleton_branch_context d) in read.
 cbn [template_erased_branch] in read.
 rw -(template_singleton_context_trans d) trans_local_length -trans_lift in read.
 fold trans in read.
 change (Ast.bbody (template_erased_branch d.(D.ic_branch))) with (trans d.(D.ic_branch).(bbody)) in read.
 destruct (infer (trans_local (D.ic_context d)) (trans d.(D.ic_branch).(bbody)))
   as [rawB|] eqn:read_body; [|discriminate].
 pose proof (old_body := template_singleton_body_typing wfΣ d typed).
 destruct (readers _ _ _ _ old_body read_body) as [[B [erasedB inferredB]]].
 rw -erasedB in read.
 set (Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1) in *.
 destruct (sort_of (trans_local (D.ic_context d)) (trans (lift0 #|Δ| R)))
   as [read_sort|] eqn:read_sorting; [|discriminate].
 destruct (compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
     (trans (lift0 #|Δ| R)) (trans B)) as [accepted|] eqn:compared; [|discriminate].
 pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
 cbn [map] in raw_branches. rw -raw_branches in read.
 destruct accepted.
 2: { injection read as <-. now apply template_head_origin_self. }
 pose proof (Ltyped := (cumul_typing wfΣ _ Conv _ _ _ left).2).
 destruct (sorts _ _ _ _ Ltyped read_sorting) as [Lread].
 pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose proof (right := ComputationalSoundness.chain_comparison_at_sort wfΣ
   (typing_unique wfΣ (D.ic_context d) _ _ _ old_body inferredB) data.2.2.2.2.2).
 pose proof (Btyped := (cumul_typing wfΣ _ Conv _ _ _ right).2).
 pose proof (same_sort := sort_of_type_unique wfΣ hNorm hInj Ltyped Lread).
 pose proof (Btyped_read := typing_sort_move (typing_wf_sort wfΣ Ltyped)
   (typing_wf_sort wfΣ Lread) same_sort (typing_wf_local Btyped) Btyped).
 pose proof (assigned := type_Sort Σ (D.ic_context d) read_sort
   (typing_wf_local Lread) (typing_wf_sort wfΣ Lread)).
 destruct (comparisons _ _ _ _ _ assigned Lread Btyped_read compared) as [guard].
 pose proof (guard_old := conv_retarget (wfΣ := wfΣ) guard Ltyped).
 assert (verdict : template_verdict Σ (D.ic_context d) (tSort p.(psort)) (lift0 #|Δ| R) B true).
 { split; [intros _; exact (sq guard_old)|intros _; reflexivity]. }
 destruct (template_singleton_accepted_sound wfΣ d typed left inferredB verdict) as [step].
 destruct (template_singleton_reduct_trans d) as [substitution [computed reduct]].
 rw trans_local_length in computed.
 rw computed /= reduct in read.
 change ((if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
   then Some (trans (tCase ci p c brs))
   else head (trans_local Γ) (trans (D.ic_reduct d))) = Some raw) in read.
 destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:fixed.
 - injection read as <-. now apply template_head_origin_self.
 - exact (template_head_origin_continue wfΣ universes n heads typed step read).
Qed.

Theorem template_case_irrelevant_head_origin_step {Γ ci p c brs T raw md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) :
 ∥ template_head_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 pose proof (read_original := read).
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 rw template_whnf_case_next in read. fold trans in read.
 unfold template_case_step in read.
 rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) irrelevant
   (template_translated_inductive_constructors _ _ _ _ _ _ body) in read.
 destruct id.(ind_ctors) as [|cd [|cd' cds]] eqn:ctors;
 destruct brs as [|br [|br' brs]];
 cbn [map] in read;
 try (match type of typed with typing _ _ ?t _ =>
   change (Some (trans t) = Some raw) in read; injection read as <-;
   now apply template_head_origin_self end).
 destruct rawid.(Ast.Env.ind_kelim) eqn:elimination;
 try (change (Some (trans (tCase ci p c [br])) = Some raw) in read;
   injection read as <-; now apply template_head_origin_self).
 pose proof (constraints := template_source_case_constraints wfΣ typed declared).
 assert (allowed : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
 { intro s. rw (template_translated_elimination _ _ _ _ _ _ body) elimination. reflexivity. }
 destruct branches as [size branch_types].
 assert (constructor : nth_error id.(ind_ctors) 0 = Some cd) by (now rw ctors).
 pose proof (branch_shape := (All2i_nth_error branch_types constructor (eq_refl : nth_error [br] 0 = Some br)).1).
 assert (d : D.irrelevant_case_data Σ Γ ci p c [br]).
 { refine {| D.ic_mdecl := md; D.ic_idecl := id; D.ic_cdecl := cd; D.ic_branch := br;
     D.ic_declared := declared; D.ic_relevance := irrelevant; D.ic_elimination := allowed;
     D.ic_one_constructor := ctors; D.ic_one_branch := eq_refl;
     D.ic_constraints := constraints; D.ic_branch_context := branch_shape |}. }
 exact (template_singleton_head_origin_step d typed read_original).
Qed.

Theorem template_case_head_origin_step {Γ ci p c brs T raw}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) :
 ∥ template_head_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md [id [declared rest]]]].
 destruct id.(ind_relevance) eqn:relevance.
 - exact (template_case_relevant_head_origin_step wfΣ hInj translated universes n heads typed declared relevance read).
 - exact (template_case_irrelevant_head_origin_step typed declared relevance read).
Qed.
End SingletonHead.
