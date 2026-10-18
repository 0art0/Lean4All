(* Distributed under the terms of the MIT license. *)
(** Certified source progress for singleton preparation. *)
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


From MetaRocq.SafeChecker Require Import TemplateConversionWhnfCaseGuard TemplateConversionCaseSimulation TemplateConversionErasedHeadOrder PCUICConversionCongruence.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
Module C := TypingCertificates.
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition template_singleton_prepare declarations
 (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ ci (p : Ast.predicate Ast.term) c brs : option Ast.term :=
 let* (md,id) := template_inductive declarations ci.(ci_ind) in
 match id.(Ast.Env.ind_relevance),id.(Ast.Env.ind_ctors),brs,id.(Ast.Env.ind_kelim) with
 | Irrelevant,[cd],[br],IntoAny =>
   let* C := infer Γ c in let* C' := head Γ C in
   let '(h,args) := AstUtils.decompose_app C' in
   match h with Ast.tInd ind _ =>
     if eqb ind ci.(ci_ind) then
       let* result := template_motive_apply md id p (skipn ci.(ci_npar) args) c in
       let* fields := template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd p.(Ast.pparams) br.(Ast.bcontext) in
       let branchΓ := fields ++ Γ in
       let* branchType := infer branchΓ br.(Ast.bbody) in
       let result := Ast.lift #|fields| 0 result in
       let* resultSort := sort_of branchΓ result in
       let* guard := compare branchΓ (Ast.tSort resultSort) (Sort.super resultSort) result branchType in
       if guard then
         let projections := template_make_projections ci p c
           (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) #|fields| fields in
         let* values := template_context_values fields (List.rev projections) in
         Some (Ast.subst0 values br.(Ast.bbody))
       else None
     else None
   | _ => None end
 | _,_,_,_ => None
 end.

Lemma template_singleton_prepared_evaluation declarations universes head sort_of infer compare
 Γ ci p c brs reduct
 (prepared : template_singleton_prepare declarations head sort_of infer compare Γ ci p c brs = Some reduct) :
 template_case_step declarations universes head sort_of infer compare Γ ci p c brs =
 if eqb_template_term reduct (Ast.tCase ci p c brs) then Some (Ast.tCase ci p c brs) else head Γ reduct.
Proof.
 unfold template_singleton_prepare in prepared. unfold template_case_step.
 repeat match type of prepared with
 | context [match ?value with _ => _ end] =>
   destruct value eqn:?; cbn beta iota zeta in prepared |- *; try discriminate
 end.
 all: injection prepared as <-; reflexivity.
Qed.

Lemma template_trans_case_source t ci rawp rawc rawbrs
 (erased : trans t = Ast.tCase ci rawp rawc rawbrs) :
 ∑ p c brs, (t = tCase ci p c brs) *
   ((template_erased_predicate p = rawp) * ((trans c = rawc) * (map template_erased_branch brs = rawbrs))).
Proof.
 destruct t; cbn [trans] in erased; try discriminate.
 - destruct (trans t3); discriminate.
 - destruct args; discriminate.
 - destruct args; discriminate.
 - change (Ast.tCase indn (template_erased_predicate p) (trans t) (map template_erased_branch brs) =
     Ast.tCase ci rawp rawc rawbrs) in erased.
   injection erased as <- <- <- <-. exists p, t, brs. repeat split; reflexivity.
 - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Lemma template_map_singleton_source {X Y} (f : X -> Y) xs y
 (erased : map f xs = [y]) : ∑ x, (xs = [x]) * (f x = y).
Proof.
 destruct xs as [|x [|x' xs]]; cbn in erased; try discriminate.
 exists x. split; [reflexivity|now injection erased].
Qed.

Section SingletonHead.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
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

Theorem template_singleton_preparation_progress {Γ ci p c brs T raw}
 (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (read : template_singleton_prepare declarations head sort_of infer compare (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) = Some raw) :
 ∥ ∑ result, C.whred1 Σ Γ (tCase ci p c brs) result * typing Σ Γ result T * (trans result = raw) ∥.
Proof.
 pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
   d.(D.ic_declared) d.(D.ic_constraints) typed).
 destruct parts as [returned [scrutinee [side rest]]].
 destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
   as [rawmd [rawid [[block body] lookup]]].
 unfold template_singleton_prepare in read. fold trans in read.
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
 destruct accepted; [|discriminate].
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
 injection read as <-.
 destruct (template_singleton_accepted_certified_step wfΣ hNorm hInj hComparison d typed left inferredB verdict)
   as [certified_step].
 sq. exists (D.ic_reduct d). exact ((certified_step, (cumul_typing wfΣ _ Conv _ _ _ step).2), eq_refl).
Qed.



Theorem template_singleton_preparation_lifts_erasure {Γ ci p c brs T raw}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (prepared : template_singleton_prepare declarations head sort_of infer compare (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) = Some raw) :
 forall t, typing Σ Γ t T -> trans t = trans (tCase ci p c brs) ->
 ∥ ∑ result, C.whred1 Σ Γ t result * typing Σ Γ result T * (trans result = raw) ∥.
Proof.
 intros t typed_t erased.
 change (trans t = Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) in erased.
 destruct (template_trans_case_source _ _ _ _ _ erased)
   as [p' [c' [brs' [source [erasedp [erasedc erasedbrs]]]]]]. subst t.
 pose proof (single := erasedbrs). rw d.(D.ic_one_branch) /= in single.
 destruct (template_map_singleton_source _ _ _ single) as [br' [branches_shape erased_branch]].
 subst brs'.
 pose proof (declared := d.(D.ic_declared)).
 destruct (case_node_data (sq wfΣ) declared (sq typed_t)) as [[returned [scrutinee [side branches]]]].
 destruct branches as [count branch_types].
 assert (constructor : nth_error d.(D.ic_idecl).(ind_ctors) 0 = Some d.(D.ic_cdecl)) by (now rw d.(D.ic_one_constructor)).
 pose proof (shape := (All2i_nth_error branch_types constructor (eq_refl : nth_error [br'] 0 = Some br')).1).
 pose proof (constraints := template_source_case_constraints wfΣ typed_t declared).
 assert (d' : D.irrelevant_case_data Σ Γ ci p' c' [br']).
 { exact
   {| D.ic_mdecl := d.(D.ic_mdecl); D.ic_idecl := d.(D.ic_idecl); D.ic_cdecl := d.(D.ic_cdecl);
      D.ic_branch := br'; D.ic_declared := declared; D.ic_relevance := d.(D.ic_relevance);
      D.ic_elimination := d.(D.ic_elimination); D.ic_one_constructor := d.(D.ic_one_constructor);
      D.ic_one_branch := eq_refl; D.ic_constraints := constraints; D.ic_branch_context := shape |}. }
 assert (prepared' : template_singleton_prepare declarations head sort_of infer compare (trans_local Γ)
   ci (template_erased_predicate p') (trans c') (map template_erased_branch [br']) = Some raw).
 { now rw erasedp erasedc erasedbrs. }
 exact (template_singleton_preparation_progress d' typed_t prepared').
Qed.


Theorem template_singleton_preparation_no_fixed_point {Γ ci p c brs T s raw}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false)
 (prepared : template_singleton_prepare declarations head sort_of infer compare (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) = Some raw) :
 eqb_template_term raw (trans (tCase ci p c brs)) = false.
Proof.
 destruct (eqb_template_term raw (trans (tCase ci p c brs))) eqn:fixed; [|reflexivity].
 apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in fixed.
 pose (state := ({| template_head_term := trans (tCase ci p c brs);
   template_head_source := sq (tCase ci p c brs; (typed, eq_refl)) |} : template_typed_head Σ Γ T)).
 exfalso. apply (template_erased_head_no_fixed_point Σ Γ T wfΣ hNorm hInj s sorted nonproof state).
 intros source typed_source erased_source.
 change (trans source = trans (tCase ci p c brs)) in erased_source.
 destruct (template_singleton_preparation_lifts_erasure d typed prepared source typed_source erased_source)
   as [[result [[step typed_result] erased_result]]].
 sq. exists result. split; [exact (step, typed_result)|].
 exact (eq_trans erased_result fixed).
Qed.
End SingletonHead.
