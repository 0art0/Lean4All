(* Distributed under the terms of the MIT license. *)
(** Annotated specification for typed constructor abstraction. Uniformity is
    typed conversion, including SProp proof irrelevance. Only nonproof sources
    may traverse children or take selected reductions. Restoration preserves
    typing and conversion without asking proof parameters to reduce.

    This is the target of typed worker reflection and is equivalent to the
    comparison abstraction used by constructor well-formedness. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGuardSpecification
 PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping PCUICCumulativitySpec
 PCUICWfUniverses PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration
 PCUICNestedPositivityBinderTyping PCUICNestedPositivityAbsenceReduction PCUICNestedPositivityFreshness
 TemplateNestedPositivityAbstractionReflection PCUICPositivityTypedReduction PCUICPositivityStaged.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Specification.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}.
Definition nested_typed_nonproof (Σ:global_env_ext) Γ t:=
 ∑ A s,typing Σ Γ t A * typing Σ Γ A(tSort s) * (s<>sSProp).
Definition nested_typed_uniform_parameters(Σ:global_env_ext) Γ:=
 All2(fun a b=>∑ A,cumulSpec0 typing Σ Γ Conv a b A).
Inductive typed_abstract_nested_constructor (Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat):
 list term->context->term->term->Type:=
| tanc_closed parameters Γ t:
 no_ind_occ owner.(inductive_mind)t ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t t
| tanc_recursive parameters Γ args:
 nested_typed_nonproof Σ Γ(tInd owner u args) ->
 nested_typed_uniform_parameters Σ Γ(firstn nrec args)parameters ->
 All(fun t => Box(no_ind_occ owner.(inductive_mind) t))args ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ
   (tInd owner u args)(tInd marker u(skipn nrec args))
| tanc_inductive parameters Γ ind v args outputs:
 nested_typed_nonproof Σ Γ(tInd ind v args) ->
 ind.(inductive_mind)<>owner.(inductive_mind) ->
 All2(typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ)args outputs ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tInd ind v args)(tInd ind v outputs)
| tanc_product parameters Γ na sa sb A B A' B':
 nested_typed_nonproof Σ Γ(tProd na sa sb A B) ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
 typed_abstract_nested_constructor Σ owner marker u nrec(map(lift 1 0)parameters)(vass na sa A::Γ)B B' ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tProd na sa sb A B)(tProd na sa sb A' B')
| tanc_lambda parameters Γ na sa sb A B b A' b':
 nested_typed_nonproof Σ Γ(tLambda na sa sb A B b) ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
 typed_abstract_nested_constructor Σ owner marker u nrec(map(lift 1 0)parameters)(vass na sa A::Γ)b b' ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tLambda na sa sb A B b)(tLambda na sa sb A' B b')
| tanc_reduction parameters Γ t next output:
 nested_typed_nonproof Σ Γ t ->
 positivity_reduction Σ Γ t next ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ next output ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t output
| tanc_up parameters Γ s s' A A':
 nested_typed_nonproof Σ Γ(tUp s s' A) ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ A A' ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ(tUp s s' A)(tUp s s' A').
End Specification.
Section Restoration.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).
(** The shared specification is independent of the environment induction's
    auxiliary typing predicate. Reflexive comparisons encode the same typing
    evidence as the concrete PCUIC nonproof witness. *)
Lemma nested_typed_nonproof_to_comparison Γ t:
 nested_typed_nonproof Σ Γ t -> nested_comparison_nonproof(cumulSpec0 typing)Σ Γ t.
Proof.
 intros[A[s[[typed sorted]nonproof]]]. exists A,s.
 split;[split;now apply cumul_Refl|exact (box nonproof)].
Qed.
Lemma nested_comparison_nonproof_to_typed Γ t:
 nested_comparison_nonproof(cumulSpec0 typing)Σ Γ t -> nested_typed_nonproof Σ Γ t.
Proof.
 intros[A[s[[typed sorted]nonproof]]]. exists A,s.
 split;[split|exact (unbox nonproof)].
 - exact(cumul_typing wfΣ _ _ _ _ _ typed).1.
 - exact(cumul_typing wfΣ _ _ _ _ _ sorted).1.
Qed.
Theorem nested_typed_abstraction_to_common owner marker u nrec:
 forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 comparison_abstract_nested_constructor(cumulSpec0 typing)Σ owner marker u nrec parameters Γ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstracted.
 destruct abstracted as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign children|
   parameters Γ na sa sb A B A' B' nonproof domain codomain|
   parameters Γ na sa sb A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduced rest|
   parameters Γ s s' A A' nonproof inner].
 - now apply canc_closed.
 - apply canc_recursive;[now apply nested_typed_nonproof_to_comparison|exact uniform|exact absent].
 - apply canc_inductive;[now apply nested_typed_nonproof_to_comparison|exact foreign|].
   clear nonproof. revert args outputs children. fix pairs 3. intros xs ys children.
   destruct children;constructor;[eapply transport|eapply pairs];eassumption.
 - apply canc_product;[now apply nested_typed_nonproof_to_comparison|eapply transport|eapply transport];eassumption.
 - apply canc_lambda;[now apply nested_typed_nonproof_to_comparison|eapply transport|eapply transport];eassumption.
 - eapply canc_reduction;[now apply nested_typed_nonproof_to_comparison|exact reduced|eapply transport;exact rest].
 - apply canc_up;[now apply nested_typed_nonproof_to_comparison|eapply transport;exact inner].
Qed.
Theorem nested_common_abstraction_to_typed owner marker u nrec:
 forall parameters Γ source output,
 comparison_abstract_nested_constructor(cumulSpec0 typing)Σ owner marker u nrec parameters Γ source output ->
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstracted.
 destruct abstracted as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign children|
   parameters Γ na sa sb A B A' B' nonproof domain codomain|
   parameters Γ na sa sb A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduced rest|
   parameters Γ s s' A A' nonproof inner].
 - now apply tanc_closed.
 - apply tanc_recursive;[now apply nested_comparison_nonproof_to_typed|exact uniform|exact absent].
 - apply tanc_inductive;[now apply nested_comparison_nonproof_to_typed|exact foreign|].
   clear nonproof. revert args outputs children. fix pairs 3. intros xs ys children.
   destruct children;constructor;[eapply transport|eapply pairs];eassumption.
 - apply tanc_product;[now apply nested_comparison_nonproof_to_typed|eapply transport|eapply transport];eassumption.
 - apply tanc_lambda;[now apply nested_comparison_nonproof_to_typed|eapply transport|eapply transport];eassumption.
 - eapply tanc_reduction;[now apply nested_comparison_nonproof_to_typed|exact reduced|eapply transport;exact rest].
 - apply tanc_up;[now apply nested_comparison_nonproof_to_typed|eapply transport;exact inner].
Qed.
Lemma nested_typed_uniform_arguments_conversion Γ nrec args parameters
 (uniform:nested_typed_uniform_parameters Σ Γ(firstn nrec args)parameters):
 All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
 args(parameters++skipn nrec args).
Proof.
 assert(prefix:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   (firstn nrec args)parameters).
 { eapply All2_impl;[exact uniform|]. intros a b[T converted]A typed.
   exact(conversion_retype wfΣ converted typed). }
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A typed. now apply cumul_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _ prefix tail)as compared.
 now rw firstn_skipn in compared.
Qed.
Theorem nested_typed_abstraction_restoration owner marker u nrec
 (fresh:lookup_env Σ marker.(inductive_mind)=None):
 forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T,typing Σ Γ source T -> no_ind_occ marker.(inductive_mind)source ->
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 fix restore 5. intros parameters Γ source output abstraction T typed missing.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args nonproof uniform absent
 |parameters Γ ind inst args outputs nonproof foreign fields
 |parameters Γ na sa sb A B A' B' nonproof domain body
 |parameters Γ na sa sb A B b A' b' nonproof domain body
 |parameters Γ t next output nonproof reduction rest
 |parameters Γ s s' A A' nonproof inner].
 - rw (nested_restore_marker_absent marker owner t parameters missing). now apply cumul_Refl.
 - cbn[nested_restore_marker]. rw eqb_refl.
   assert(arguments:All(no_ind_occ marker.(inductive_mind))args).
   { cbn in missing. apply andb_and in missing as [_ free]. now apply forallb_All. }
   assert(unchanged:map(nested_restore_marker marker owner parameters)(skipn nrec args)=skipn nrec args).
   { transitivity(map(fun x:term=>x)(skipn nrec args));[|apply map_id].
     apply map_ext_in. intros arg member.
     destruct(All_In _ _ _ member (All_skipn (n:=nrec) arguments))as[free].
     now apply nested_restore_marker_absent. }
   rw unchanged. eapply(nested_inductive_arguments_conversion wfΣ hInj hHeads hNorm);[exact typed|].
   now apply nested_typed_uniform_arguments_conversion.
 - cbn[nested_restore_marker].
   assert(different:ind<>marker).
   { intro same;subst ind. cbn in missing. rw eqb_refl in missing. discriminate. }
   destruct(eqb_specT ind marker);[contradiction|].
   eapply(nested_inductive_arguments_conversion wfΣ hInj hHeads hNorm);[exact typed|].
   cbn in missing. apply andb_and in missing as [_ free]. apply forallb_All in free.
   clear typed nonproof foreign different n. revert free.
   induction fields as[|arg out args outputs child children ih];intro free;cbn;[constructor|].
   destruct(nested_all_uncons free)as[head tail]. constructor.
   + intros A typed. exact(restore _ _ _ _ child _ typed head).
   + now apply ih.
 - cbn in missing. apply andb_and in missing as[freeA freeB]. cbn[nested_restore_marker].
   pose proof(annotated_prod_decl typed)as dom_typed.
   pose proof(inversion_Prod_codom typed)as body_typed.
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeB)as cB.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tProd na sa sb A B)
     (tProd na sa sb(nested_restore_marker marker owner parameters A')
       (nested_restore_marker marker owner(map(lift 1 0)parameters)B'))
     (tSort(Sort.sort_of_product sa sb))).
   { eapply cumul_Prod;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA|exact cB].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ body_typed). }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. apply andb_and in missing as[freeA freeb]. cbn[nested_restore_marker].
   destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom_typed[cod_typed body_typed]].
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeb)as cb.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tLambda na sa sb A B b)
     (tLambda na sa sb(nested_restore_marker marker owner parameters A')B
       (nested_restore_marker marker owner(map(lift 1 0)parameters)b'))(tProd na sa sb A B)).
   { eapply cumul_Lambda;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA| |exact cb].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ cod_typed).
     - now apply cumul_Refl. }
   exact(conversion_retype wfΣ compared typed).
 - pose proof(positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)as next_typed.
   pose proof(nested_no_ind_occ_reduction wfΣ marker.(inductive_mind) fresh _ _ _ reduction missing)as next_missing.
   pose proof(restore _ _ _ _ rest _ next_typed next_missing)as compared.
   eapply cumul_Trans;[exact(typing_closed_context typed)| |exact compared].
   exact(nested_head_reduction_comparison wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).
 - cbn in missing. cbn[nested_restore_marker].
   destruct(PCUICConversionBoundary.inversion_tUp typed) as [A_typed [wf_target order]].
   pose proof(restore _ _ _ _ inner _ A_typed missing) as cA.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tUp s s' A)
     (tUp s s'(nested_restore_marker marker owner parameters A'))(tSort s')).
   { eapply cumul_Up; first [exact(typing_wf_sort wfΣ A_typed)|exact wf_target
       |apply compare_sort_refl|exact order|exact cA]. }
   exact(conversion_retype wfΣ compared typed).
Qed.

Corollary nested_fresh_typed_abstraction_restoration owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply nested_typed_abstraction_restoration;[exact fresh|exact abstraction|exact typed|].
 eapply typing_undeclared_inductive_absent;eassumption.
Qed.
Corollary nested_fresh_typed_abstraction_restoration_typing owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 typing Σ Γ(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply cumul_typing;[exact wfΣ|].
 eapply nested_fresh_typed_abstraction_restoration;eassumption.
Qed.
End Restoration.

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalComplete.
Section ProofOpacity.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ).
Lemma nested_typed_nonproof_excludes_proof Γ t P
 (nonproof:nested_typed_nonproof Σ Γ t)(proof:typing Σ Γ t P)
 (proposition:typing Σ Γ P(tSort sSProp)):False.
Proof.
 destruct nonproof as[A[s[[typed sorted]different]]].
 eapply(term_relevance_unique wfΣ hNorm hInj typed proof).
 - exists s. split;[exact sorted|]. constructor. destruct s;cbn in *;try congruence;reflexivity.
 - exists sSProp. split;[exact proposition|constructor;reflexivity].
Qed.
Theorem nested_typed_proof_abstraction_identity owner marker u nrec parameters Γ t output P
 (abstracted:typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ t output):
 typing Σ Γ t P -> typing Σ Γ P(tSort sSProp) -> output=t.
Proof.
 destruct abstracted;intros typed sorted;[reflexivity|..].
 all: exfalso;eapply nested_typed_nonproof_excludes_proof;eassumption.
Qed.
Theorem nested_common_proof_abstraction_identity owner marker u nrec parameters Γ t output P
 (abstracted:comparison_abstract_nested_constructor(cumulSpec0 typing)
   Σ owner marker u nrec parameters Γ t output):
 typing Σ Γ t P -> typing Σ Γ P(tSort sSProp) -> output=t.
Proof.
 apply(nested_typed_proof_abstraction_identity owner marker u nrec parameters Γ t output P).
 eapply nested_common_abstraction_to_typed;[exact wfΣ|exact abstracted].
Qed.
End ProofOpacity.
Lemma nested_uniform_proof_parameter {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 Σ Γ p q P(typed_p:typing Σ Γ p P)(typed_q:typing Σ Γ q P)
 (sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_uniform_parameters Σ Γ[p][q].
Proof.
 constructor;[|constructor]. exists P. apply cumul_PI;[exact typed_p|exact typed_q|].
 exists sSProp. split;[exact sorted|constructor;reflexivity].
Qed.
