(* Distributed under the terms of the MIT license. *)
(** Weak-head certificates for Template application evaluation. *)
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


From MetaRocq.SafeChecker Require Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape
 TemplateConversionCaseSimulation.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.



From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICCertifiedHeadComputation
 PCUICCertifiedTypeComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
Module C := TypingCertificates.


Section ApplicationRelevance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).
Lemma template_relevant_application_head {Γ na sa sb A B f a T s}
 (typed : typing Σ Γ (tApp na sa sb A B f a) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false) :
 ∑ sf, typing Σ Γ (tProd na sa sb A B) (tSort sf) * (Sort.is_sprop sf = false).
Proof.
 destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
 assert (cod_relevant : Sort.is_sprop sb = false).
 { destruct (Sort.is_sprop sb) eqn:proof; [|reflexivity].
   exfalso.
   pose proof (principal := template_source_head_typing wfΣ typed
      (head_App Σ Γ na sa sb A B f a)).
   eapply (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed principal).
   - exists s. split; [exact sorted|]. destruct s; try discriminate nonproof; reflexivity.
   - exists sb. split; [exact (substitution0 codomain argument)|].
     destruct sb; try discriminate proof; reflexivity. }
 exists (Sort.sort_of_product sa sb). split.
 - eapply type_Prod; eassumption.
 - destruct sa, sb; try discriminate cod_relevant; reflexivity.
Qed.

Lemma template_relevant_spine_head {Γ f args T s}
 (typed : typing Σ Γ (mkApps f args) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false) :
 ∥ ∑ C sf, typing Σ Γ f C * typing Σ Γ C (tSort sf) * (Sort.is_sprop sf = false) ∥.
Proof.
 induction args as [|a args ih] in f, T, s, typed, sorted, nonproof |- *.
 - sq. exists T, s. exact ((typed, sorted), nonproof).
 - destruct (ih (mkApp a f) T s typed sorted nonproof) as [[X [sx [[first first_sort] first_relevance]]]].
   destruct a as [na sa sb A B value].
   destruct (template_relevant_application_head first first_sort first_relevance) as [sf [product relevant]].
   sq. exists (tProd na sa sb A B), sf. exact ((annotated_app_head first, product), relevant).
Qed.
End ApplicationRelevance.

Section FixWhnfShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Lemma template_normalized_fix_argument_whnf {Γ ds idx args T s narg fn a}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false)
 (unfolded : unfold_fix ds idx = Some (narg, fn))
 (selected : nth_error args narg = Some a)
 (normal : D.whnf Σ Γ a.(aa_arg))
 (not_constructor : is_constructor narg (map aa_arg args) = false) :
 ∥ D.whnf Σ Γ (mkApps (tFix ds idx) args) ∥.
Proof.
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument domain].
 pose proof (certified_arg := ComputationalCertification.computational_derivation_certification wfΣ hInj normal _ argument).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction stopped]].
 unfold C.whred in reduction. depelim reduction.
 - sq. exact (certified_whnf_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ stopped typed).
 - exfalso.
   destruct (PCUICNormalComplete.normal_derivation_step_fix_cases _ reduction1
      ds idx args narg fn eq_refl unfolded) as [a' [found [relevance [constructor|[next step]]]]].
   + congruence.
   + rw selected in found. injection found as <-.
     exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_arg step).
Qed.
End FixWhnfShape.

Section FunctionHeadShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Lemma template_product_head_not_sort_or_product {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B)) :
 match f with tSort _ | tProd _ _ _ _ _ => False | _ => True end.
Proof.
 destruct (typing_head_chain typed) as [C [canonical chain]].
 pose proof (canonical_typed := template_source_head_typing wfΣ typed canonical).
 destruct f; try exact I.
 all: depelim canonical; exfalso.
 all: destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s product].
 all: destruct (annotated_typing_boundary (wfΣ := wfΣ) canonical_typed) as [r result].
 all: pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed canonical_typed product).
 all: lazymatch type of result with typing _ _ ?Y _ =>
   destruct (property1_product_left hInj Γ Conv na sa sb A B Y s r s
    (C.dn_whnf_prod _ _ _ _ _ _ _) (C.dn_whnf_sort _ _ _) product result types)
    as [na' [sa' [sb' [A' [B' [impossible rest]]]]]]; discriminate impossible end.
Qed.
End FunctionHeadShape.

Lemma template_certified_spine_head_whnf {cf : checker_flags} {Σ : global_env_ext} Γ f args :
 C.whnf Σ Γ (mkApps f args) -> C.whnf Σ Γ f.
Proof.
 induction args as [|a args ih] in f |- *; intro normal; [exact normal|].
 specialize (ih (mkApp a f) normal). destruct a as [na sa sb A B value].
 exact (PCUICNormalComplete.application_whnf_function _ _ _ _ _ _ _ _ ih).
Qed.

Lemma template_whne_spine {cf : checker_flags} {Σ : global_env_ext} Γ f args :
 D.whne Σ Γ f -> isFixApp f = false -> D.whne Σ Γ (mkApps f args).
Proof.
 intros neutral ordinary. induction args as [|a args ih] in f, neutral, ordinary |- *.
 - exact neutral.
 - apply ih.
   + destruct a. now apply D.dn_whne_app.
   + change (isFixApp (mkApps f [a]) = false).
     unfold isFixApp in ordinary |- *. now rw head_mkApps.
Qed.

Definition template_raw_constructor_head (t : Ast.term) :=
 match t with Ast.tConstruct _ _ _ => true | _ => false end.
Lemma template_source_not_constructor t h args
 (decomposed : AstUtils.decompose_app (trans t) = (h, args))
 (not_constructor : template_raw_constructor_head h = false) : isConstruct_app t = false.
Proof.
 destruct t; try reflexivity.
 cbn [trans] in decomposed.
 lazymatch type of decomposed with
 | AstUtils.decompose_app (Ast.mkApps (Ast.tConstruct ?i ?k ?u) _) = _ =>
   rw (AstUtils.decompose_app_mkApps (Ast.tConstruct i k u) _ eq_refl) in decomposed
 end.
 injection decomposed as <- ignored. discriminate not_constructor.
Qed.

From MetaRocq.SafeChecker Require Import TemplateConversionApplication TemplateConversionWhnfSimulation
  PCUICFixArgumentRelevance.
Section FixApplicationWhnfStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Lemma template_application_fix_whnf_origin_step {Γ ds idx args T source_sort raw}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (read : template_application_step head (trans_local Γ)
   (trans (tFix ds idx)) (map (fun a => trans a.(aa_arg)) args) = Some raw) :
 ∥ template_whnf_origin Σ Γ (mkApps (tFix ds idx) args) T raw ∥.
Proof.
 change (template_application_step head (trans_local Γ)
   (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) args) = Some raw) in read.
 cbn [template_application_step] in read. rw trans_unfold_fix in read.
 destruct (unfold_fix ds idx) as [[narg body]|] eqn:unfolded; [|discriminate].
 cbn [option_map fst snd] in read. rw nth_error_map in read.
 destruct (nth_error args narg) as [a|] eqn:selected.
 2: { cbn [option_map fst snd] in read. rw -(trans_mkApps (tFix ds idx) args) in read. injection read as <-.
      eapply template_whnf_origin_self; [exact typed| |reflexivity].
      apply D.dn_whnf_ne. eapply D.dn_whne_fix_short; [exact unfolded|now rw nth_error_map selected]. }
 cbn [option_map fst snd] in read.
 assert (declared : ∑ d, nth_error ds idx = Some d × d.(rarg) = narg).
 { unfold unfold_fix in unfolded. destruct (nth_error ds idx) as [d|]; [|discriminate].
   injection unfolded as same _. exists d. split; [reflexivity|exact same]. }
 destruct declared as [d [declared same_rarg]].
 rw trans_fix_relevance declared in read. cbv beta iota in read.
 destruct (telescope_binder d.(rarg) d.(dtype)) as [na|] eqn:binder; [|discriminate].
 cbn [option_map] in read.
 destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [at_domain domain].
 rw -same_rarg in selected.
 destruct (fix_argument_relevance wfΣ hInj typed declared binder selected at_domain)
   as [sA [sortedA relevance]].
 rw same_rarg in selected.
 destruct (binder_relevance na) eqn:irrelevant.
 2: { rw -(trans_mkApps (tFix ds idx) args) in read. injection read as <-.
   eapply template_whnf_origin_self; [exact typed| |reflexivity].
   apply D.dn_whnf_ne. eapply D.dn_whne_fix_irrel; [exact unfolded|exact selected|].
   exact (eq_trans (sort_relevance_unique wfΣ hInj domain sortedA) relevance). }
 assert (nonproof_arg : Sort.is_sprop sA = false).
 { destruct sA; cbn in relevance; try discriminate; reflexivity. }
 - destruct (head (trans_local Γ) (trans a.(aa_arg))) as [rawarg|] eqn:read_arg; [|discriminate].
   destruct (strong_heads _ _ _ _ _ at_domain sortedA nonproof_arg read_arg)
     as [[value [erased_value [converted normal_value]]]].
   pose proof (atA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (replaced := template_replace_spine_conversion wfΣ typed selected converted).
   pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ replaced).2).
   pose proof (selected' := template_replace_spine_selected args narg a value selected).
   rw -erased_value in read.
   rw -(template_replace_spine_trans args narg a value) in read.
   destruct (AstUtils.decompose_app (trans value)) as [h values] eqn:decomposed.
   assert (stuck : isConstruct_app value = false ->
       ∥ template_whnf_origin Σ Γ (mkApps (tFix ds idx) args) T
          (trans (mkApps (tFix ds idx) (template_replace_spine args narg a value))) ∥).
   { intro not_constructor.
     destruct (template_normalized_fix_argument_whnf wfΣ hNorm hInj hComparison
       typed' sorted nonproof unfolded selected' normal_value
       ltac:(unfold is_constructor; rw nth_error_map selected'; exact not_constructor)) as [normal].
     sq. eexists. split; [reflexivity|exact (replaced, normal)]. }
   destruct h; try (
     rw -(trans_mkApps (tFix ds idx) _) in read; injection read as <-;
     apply stuck; exact (template_source_not_constructor _ _ _ decomposed eq_refl)).
   destruct (template_trans_constructor_inv wfΣ hInj atA decomposed)
     as [fields [shape arguments]]. subst value.
   assert (relevant : is_relevant typing Σ Γ a.(aa_dom)).
   { exists sA. split; [exact sortedA|exact relevance]. }
   assert (constructor : is_constructor narg
       (map aa_arg (template_replace_spine args narg a (tConstruct ind idx0 u fields))) = true).
   { unfold is_constructor. rw nth_error_map selected'. reflexivity. }
   pose proof (unfolding := cumul_fix typing Σ Γ Conv ds idx
     (template_replace_spine args narg a (tConstruct ind idx0 u fields)) narg body
     (template_replace_argument a (tConstruct ind idx0 u fields)) a.(aa_dom) T
     typed' unfolded constructor selected' atA relevant).
   rw -(trans_mkApps body _) in read.
   assert (to_body : cumulSpec0 typing Σ Γ Conv (mkApps (tFix ds idx) args)
       (mkApps body (template_replace_spine args narg a (tConstruct ind idx0 u fields))) T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact replaced|exact unfolding]. }
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof to_body read).
Qed.
End FixApplicationWhnfStep.

Section ApplicationWhnfStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Lemma template_application_spine_whnf_origin_step {Γ f args T source_sort raw}
 (typed : typing Σ Γ (mkApps f args) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (nonempty : args <> []) (not_app : isApp f = false) (normal : D.whnf Σ Γ f)
 (read : template_application_step head (trans_local Γ)
   (trans f) (map (fun a => trans a.(aa_arg)) args) = Some raw) :
 ∥ template_whnf_origin Σ Γ (mkApps f args) T raw ∥.
Proof.
 destruct args as [|a args]; [contradiction|].
 pose proof (prefix_typed := typed).
 change (typing Σ Γ (mkApps (mkApp a f) args) T) in prefix_typed.
 destruct (template_mkApps_components_typed prefix_typed) as [[C first_app] _].
 pose proof (function_typed := annotated_app_head first_app).
 pose proof (not_saturated := template_product_head_not_saturated wfΣ hInj function_typed).
 pose proof (not_sort := template_product_head_not_sort_or_product wfΣ hInj function_typed).
 pose proof (supported := template_source_supported function_typed).
 destruct f as [i|ident|i es|s|na sa sb A B|na sa sb A B body|
   na sa b A body B|na sa sb A B f a'|kn inst|ind inst values|
   ind k inst values|ci p c brs|p inst pars s c|ds idx|ds idx|prim];
   try contradiction; try discriminate not_app;
   try (match type of typed with typing _ _ (mkApps ?f ?args) _ =>
     change (Some (Ast.mkApps (trans f) (map (fun a => trans a.(aa_arg)) args)) = Some raw) in read;
     rw -(trans_mkApps f args) in read; injection read as <-;
     eapply template_whnf_origin_self; [exact typed| |reflexivity];
     apply D.dn_whnf_ne; apply template_whne_spine;
       [depelim normal; try head_absurd; assumption|reflexivity]
   end).
 - change (head (trans_local Γ)
     (Ast.mkApps (Ast.subst0 [trans a.(aa_arg)] (trans body))
       (map (fun a => trans a.(aa_arg)) args)) = Some raw) in read.
   rw -(trans_subst body [a.(aa_arg)] 0)
     -(trans_mkApps (subst0 [a.(aa_arg)] body) args) in read.
   assert (beta : cumulSpec0 typing Σ Γ Conv
     (mkApps (tLambda na sa sb A B body) (a :: args))
     (mkApps (subst0 [a.(aa_arg)] body) args) T).
   { eapply (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ
       (mkApp a (tLambda na sa sb A B body)) (subst0 [a.(aa_arg)] body) args).
     - intros U atU. exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj atU).
     - exact typed. }
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof beta read).
 - exact (template_application_fix_whnf_origin_step wfΣ hInj hNorm hComparison declarations universes n
     strong_heads typed sorted nonproof read).
 - change (Some (Ast.mkApps (trans (tCoFix ds idx))
       (map (fun a => trans a.(aa_arg)) (a :: args))) = Some raw) in read.
   rw -(trans_mkApps (tCoFix ds idx) _) in read. injection read as <-.
   eapply template_whnf_origin_self; [exact typed|apply D.dn_whnf_cofix_app|reflexivity].
Qed.

Theorem template_application_whnf_origin_step {Γ na sa sb A B f a T source_sort raw}
 (typed : typing Σ Γ (tApp na sa sb A B f a) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tApp na sa sb A B f a)) = Some raw) :
 ∥ template_whnf_origin Σ Γ (tApp na sa sb A B f a) T raw ∥.
Proof.
 remember (tApp na sa sb A B f a) as t eqn:source.
 destruct (decompose_app t) as [h args] eqn:decomposed.
 pose proof (rebuilt := decompose_app_inv decomposed).
 pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
 assert (nonempty : args <> []).
 { intro empty. subst args. cbn [mkApps] in rebuilt.
   rw -rebuilt source in not_app. discriminate. }
 rw rebuilt in typed |- *.
 pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
 rw rebuilt (template_trans_application_spine h args not_app no_prefix nonempty)
   template_whnf_application_next in read. fold trans in read.
 destruct (head (trans_local Γ) (trans h)) as [rawhead|] eqn:read_head; [|discriminate].
 destruct (template_relevant_spine_head wfΣ hNorm hInj typed sorted nonproof)
   as [[C [sC [[head_typed sortedC] relevantC]]]].
 destruct (strong_heads _ _ _ _ _ head_typed sortedC relevantC read_head)
   as [[g [erased [converted normal_g]]]].
 pose proof (g_typed := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (root_conversion := ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ h g args
   (fun U atU => conv_retarget (wfΣ := wfΣ) converted atU) T typed).
 destruct (decompose_app g) as [h' prefix] eqn:source_g.
 pose proof (rebuilt_g := decompose_app_inv source_g).
 pose proof (certified_g := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_g _ g_typed).
 rw rebuilt_g in certified_g.
 pose proof (certified_h' := template_certified_spine_head_whnf _ _ _ certified_g).
 rw rebuilt_g -mkApps_app in root_conversion.
 pose proof (new_typed := (cumul_typing wfΣ _ Conv _ _ _ root_conversion).2).
 destruct (template_mkApps_components_typed new_typed) as [[C' h'_typed] _].
 pose proof (normal_h' := certified_whnf_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ certified_h' h'_typed).
 pose proof (new_not_app := decompose_app_notApp _ _ _ source_g).
 assert (new_nonempty : prefix ++ args <> []).
 { intro empty. apply app_eq_nil in empty as [_ empty]. contradiction. }
 pose proof (new_no_prefix := template_application_spine_no_prefix wfΣ hInj new_nonempty new_typed).
 assert (raw_head : trans h' = template_origin_head h').
 { now rw (template_origin_trans h' new_not_app) new_no_prefix. }
 rw -erased (template_decompose_trans source_g) new_no_prefix /= -raw_head -map_app in read.
 destruct (template_application_spine_whnf_origin_step new_typed sorted nonproof new_nonempty new_not_app normal_h' read)
   as [[result [result_erased [result_conversion normal_result]]]].
 sq. exists result. split; [exact result_erased|]. split; [|exact normal_result].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact root_conversion|exact result_conversion].
Qed.
End ApplicationWhnfStep.
