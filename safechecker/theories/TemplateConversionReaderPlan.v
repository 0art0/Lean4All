(* Distributed under the terms of the MIT license. *)
(** Finite normalization queries for the direct Template type reader. *)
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
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction
  TemplateConversionHeadProgress.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.PCUIC Require Import PCUICInduction PCUICSize.
Module C := TypingCertificates.

From MetaRocq.SafeChecker Require Import PCUICNormalizationCompleteness.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalStructuralComplete.

Section Plans.
Context {cf : checker_flags} {Σ : global_env_ext}.

Record template_type_query (Γ : context) (A : term) (s : sort) : Type := {
 query_head : term;
 query_form : normal_form;
 query_reduction : C.deep_red_type Σ Γ A query_head s;
 query_normal : C.deep_type_whnf Σ Γ query_head query_form s
}.
Arguments query_head {Γ A s} _.
Arguments query_form {Γ A s} _.
Arguments query_reduction {Γ A s} _.
Arguments query_normal {Γ A s} _.
Definition template_packed_query := ∑ Γ A s, template_type_query Γ A s.
Definition template_pack_query {Γ A s} (q : template_type_query Γ A s) : template_packed_query :=
 (Γ; A; s; q).
Definition template_query_complete declarations universes (q : template_packed_query) : Type :=
 let '(Γ; A; s; data) := q in
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) =
   Some (trans data.(query_head))).
Definition template_queries_complete declarations universes (qs : list template_packed_query) : Type :=
 forall q, In q qs -> template_query_complete declarations universes q.

Lemma template_queries_left declarations universes left right :
 template_queries_complete declarations universes (left ++ right) ->
 template_queries_complete declarations universes left.
Proof. intros ready q seen. apply ready. apply in_or_app. now left. Qed.
Lemma template_queries_right declarations universes left right :
 template_queries_complete declarations universes (left ++ right) ->
 template_queries_complete declarations universes right.
Proof. intros ready q seen. apply ready. apply in_or_app. now right. Qed.

Lemma template_query_conversion {Γ A s} (q : template_type_query Γ A s) :
 cumulSpec0 typing Σ Γ Conv A q.(query_head) (tSort s).
Proof. destruct q as [H n reduction normal]. unfold C.deep_red_type in reduction. depelim reduction. assumption. Qed.
Definition template_query_certificate {Γ A s} (q : template_type_query Γ A s) :
 C.deep_type Σ Γ A q.(query_form) s :=
 C.dn_type_red Σ Γ A q.(query_head) q.(query_form) s q.(query_reduction) q.(query_normal).

Lemma template_query_steps {Γ A s} (q : template_type_query Γ A s) :
 C.whred Σ Γ A q.(query_head).
Proof. destruct q as [H n reduction normal]. unfold C.deep_red_type in reduction. depelim reduction. assumption. Qed.

Lemma template_query_head_normal {Γ A s} (q : template_type_query Γ A s) :
 C.whnf Σ Γ q.(query_head).
Proof. exact (deep_type_red_whnf q.(query_reduction)). Qed.

Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Lemma template_query_of_typing Γ A s (typed : typing Σ Γ A (tSort s)) : template_type_query Γ A s.
Proof.
 destruct (certified_type_normalization wfΣ hNorm Γ A s typed) as [n cert].
 unfold C.deep_type in cert. depelim cert.
 exact {| query_head := A'; query_form := _; query_reduction := cert1; query_normal := cert2 |}.
Qed.

Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation ready := (template_queries_complete declarations universes).
Record template_reader_plan Γ t : Type := {
 plan_type : term;
 plan_typing : typing Σ Γ t plan_type;
 plan_queries : list template_packed_query;
 plan_reads : ready plan_queries -> eventually (fun fuel =>
   template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans plan_type))
}.
Record template_sort_plan Γ A : Type := {
 plan_sort : sort;
 plan_sorting : typing Σ Γ A (tSort plan_sort);
 plan_sort_queries : list template_packed_query;
 plan_sorts : ready plan_sort_queries -> eventually (fun fuel =>
   template_sort declarations universes fuel (trans_local Γ) (trans A) = Some plan_sort)
}.
Record template_reader_head_plan Γ t : Type := {
 plan_read_type : term;
 plan_type_head : term;
 plan_type_sort : sort;
 plan_subject_typed : typing Σ Γ t plan_read_type;
 plan_type_typed : typing Σ Γ plan_read_type (tSort plan_type_sort);
 plan_head_converted : cumulSpec0 typing Σ Γ Conv plan_read_type plan_type_head (tSort plan_type_sort);
 plan_head_normal : C.whnf Σ Γ plan_type_head;
 plan_head_queries : list template_packed_query;
 plan_read_heads : ready plan_head_queries ->
  eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans plan_read_type)) *
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans plan_read_type) = Some (trans plan_type_head))
}.

Lemma template_plan_from_complete Γ t :
 template_reader_complete Σ declarations universes Γ t -> template_reader_plan Γ t.
Proof.
 intros [X [typed read]]. exact {| plan_type := X; plan_typing := typed;
   plan_queries := []; plan_reads := fun _ => read |}.
Qed.

Lemma template_plan_expose {Γ t} (plan : template_reader_plan Γ t) : template_reader_head_plan Γ t.
Proof.
 destruct plan as [X inferred queries read].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing Γ X sx sortedX).
 refine {| plan_read_type := X; plan_type_head := query.(query_head); plan_type_sort := sx;
   plan_subject_typed := inferred; plan_type_typed := sortedX;
   plan_head_converted := template_query_conversion query;
   plan_head_normal := template_query_head_normal query;
   plan_head_queries := queries ++ [template_pack_query query] |}.
 intro complete. split.
 - exact (read (template_queries_left _ _ _ _ complete)).
 - refine (complete (template_pack_query query) _). apply in_or_app. right. now left.
Qed.

Lemma template_plan_sort {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 template_reader_plan Γ A -> template_sort_plan Γ A.
Proof.
 intro plan. destruct (template_plan_expose plan) as [X H sx inferred sortedX converted normal queries complete].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred
   (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
 assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sx)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)| |exact converted].
   apply cumul_Sym. exact (conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedX). }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [target [shape sorts]].
 subst H. refine {| plan_sort := target; plan_sort_queries := queries |}.
 - eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - intro ready_queries. destruct (complete ready_queries) as [read exposed].
   destruct (eventually_pair _ _ read exposed) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [read_A head_X].
   now rw template_sort_next read_A head_X.
Qed.
Lemma template_plan_product {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B)) (plan : template_reader_plan Γ f) :
 ∑ X na' sa' sb' A' B', typing Σ Γ f (tProd na' sa' sb' A' B') *
   ∑ queries, ready queries ->
    eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans f) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans (tProd na' sa' sb' A' B'))).
Proof.
 destruct (template_plan_expose plan) as [X H sx inferred sortedX converted normal queries complete].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) H (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B H sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [na' [sa' [sb' [A' [B' [shape rest]]]]]]. subst H.
 exists X, na', sa', sb', A', B'. split.
 - eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - exists queries. exact complete.
Qed.

Lemma template_plan_inductive {Γ c ind u args}
 (typed : typing Σ Γ c (tInd ind u args)) (plan : template_reader_plan Γ c) :
 ∑ X u' args', typing Σ Γ c (tInd ind u' args') *
   ∑ queries, ready queries ->
    eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans c) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans (tInd ind u' args'))).
Proof.
 destruct (template_plan_expose plan) as [X H sx inferred sortedX converted normal queries complete].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u args) H (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u args H si sx si
   (C.dn_whnf_ind Σ Γ ind u args) normal sortedI (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [u' [args' [md [id [shape rest]]]]]. subst H.
 exists X, u', args'. split.
 - eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - exists queries. exact complete.
Qed.

Context (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

(** Construction of this finite dependency list uses logical normalization,
    and does not assume that any Template head evaluation succeeds. *)
Theorem template_reader_finite_plan t : forall Γ T, typing Σ Γ t T -> template_reader_plan Γ t.
Proof.
 revert t. refine (well_founded_induction_type (well_founded_ltof term size) _ _).
 intros t ih Γ T typed.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim]; try contradiction.
 - apply template_plan_from_complete. exact (template_rel_reader_complete wfΣ declarations universes typed).
 - apply template_plan_from_complete. exact (template_sort_reader_complete wfΣ declarations universes typed).
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (template_plan_sort domain (ih A ltac:(unfold ltof; cbn; lia) Γ _ domain))
     as [readA typedA queriesA completeA].
   destruct (template_plan_sort codomain (ih B ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ codomain))
     as [readB typedB queriesB completeB].
   refine {| plan_type := tSort (Sort.sort_of_product readA readB);
     plan_typing := template_product_retyping wfΣ hInj hNorm domain relevance codomain typedA typedB;
     plan_queries := queriesA ++ queriesB |}.
   intro complete. apply template_infer_product_eventually.
   + exact (completeA (template_queries_left _ _ _ _ complete)).
   + exact (completeB (template_queries_right _ _ _ _ complete)).
 - destruct (inversion_tLambda typed) as [judge [cached body]].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ body) as [X inferred queries complete].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   refine {| plan_type := tProd na sa sX A X;
     plan_typing := template_lambda_retyping wfΣ hInj hNorm domain relevance cached body sortedX inferred;
     plan_queries := queries |}.
   intro ready_queries. exact (template_infer_lambda_eventually declarations universes Γ na sa sb A B b X sX
     (complete ready_queries)).
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached body]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vdef na sa a A) _ body) as [X inferred queries complete].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   refine {| plan_type := subst0 [a] X;
     plan_typing := template_let_retyping wfΣ hInj hNorm domain relevance value cached body sortedX inferred;
     plan_queries := queries |}.
   intro ready_queries. exact (template_infer_let_eventually declarations universes Γ na sa a A b B X
     (complete ready_queries)).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (template_plan_product function (ih f ltac:(unfold ltof; cbn; lia) Γ _ function))
     as [X [na' [sa' [sb' [A' [B' [new_function [queries complete]]]]]]]].
   refine {| plan_type := subst0 [a] B';
     plan_typing := template_application_retyping wfΣ hInj function argument new_function;
     plan_queries := queries |}.
   intro ready_queries. destruct (complete ready_queries) as [read exposed].
   destruct (eventually_pair _ _ read exposed) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   apply (@template_infer_trans_application declarations universes fuel Γ na sa sb A B f a X na' sa' sb' A' B').
   + destruct (Ast.isApp (trans f)).
     * exact (done (S fuel) ltac:(lia)).1.
     * exact (done fuel ltac:(lia)).1.
   + exact (done fuel ltac:(lia)).2.
 - apply template_plan_from_complete. exact (template_constant_reader_complete wfΣ translated universes typed).
 - apply template_plan_from_complete. exact (template_inductive_reader_complete wfΣ translated universes typed).
 - apply template_plan_from_complete. exact (template_constructor_reader_complete wfΣ translated universes typed).
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
   destruct (template_plan_inductive scrutinee (ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee))
     as [X [u [args [new_scrutinee [queries complete]]]]].
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   destruct (template_case_motive_from_exposed_head wfΣ hInj hNorm typed declared new_scrutinee block body)
     as [R [computed converted]].
   assert (same_sort : p.(psort) = ps) by (destruct side; assumption). subst ps.
   pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared returned side scrutinee).
   assert (inferred : typing Σ Γ (tCase ci p c brs) R).
   { eapply type_Cumul.
     - exact (type_Case Σ Γ ci p c brs p.(pindices) p.(psort) md id declared returned scrutinee side branches sorted).
     - exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
     - exact converted. }
   refine {| plan_type := R; plan_typing := inferred; plan_queries := queries |}.
   intro ready_queries. destruct (complete ready_queries) as [read exposed].
   destruct (eventually_pair _ _ read exposed) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [read_c exposed_C].
   rw template_infer_next /template_infer_step /= read_c exposed_C.
   change ((let '(head, arguments) := AstUtils.decompose_app
       (Ast.mkApps (Ast.tInd ci.(ci_ind) u) (map trans args)) in
     match head with
     | Ast.tInd ind _ => if eqb ind ci.(ci_ind) then
         match template_inductive declarations ind with
         | Some (md,id) => template_motive_apply md id (template_erased_predicate p)
             (skipn ci.(ci_npar) arguments) (trans c)
         | None => None end else None
     | _ => None end) = Some (trans R)).
   rw (AstUtils.decompose_app_mkApps (Ast.tInd ci.(ci_ind) u) _ eq_refl)
     ReflectEq.eqb_refl lookup -map_skipn. exact computed.
 - destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   destruct (template_plan_inductive scrutinee (ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee))
     as [X [v [args [new_scrutinee [queries complete]]]]].
   destruct (template_projection_retyping wfΣ hInj typed declared new_scrutinee) as [count inferred].
   refine {| plan_type := subst0 (c :: List.rev args) pd.(proj_type)@[v];
     plan_typing := inferred; plan_queries := queries |}.
   intro ready_queries. destruct (complete ready_queries) as [read exposed].
   destruct (eventually_pair _ _ read exposed) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [read_c exposed_C].
   exact (template_infer_trans_projection wfΣ translated universes fuel declared count read_c exposed_C).
 - apply template_plan_from_complete. exact (template_fix_reader_complete wfΣ declarations universes typed).
 - apply template_plan_from_complete. exact (template_cofix_reader_complete wfΣ declarations universes typed).
Qed.

Theorem template_sort_finite_plan {Γ A s} (typed : typing Σ Γ A (tSort s)) : template_sort_plan Γ A.
Proof. exact (template_plan_sort typed (template_reader_finite_plan A Γ _ typed)). Qed.
End Plans.
Arguments query_head {cf Σ Γ A s} _.
Arguments query_form {cf Σ Γ A s} _.
Arguments query_reduction {cf Σ Γ A s} _.
Arguments query_normal {cf Σ Γ A s} _.


(** These neutral endpoints do not consult the type reader or singleton
    comparison. Their application arguments are left untouched. *)
Fixpoint template_reader_free_neutral (t : term) : bool :=
 match t with
 | tRel _ | tConst _ _ => true
 | tApp _ _ _ _ _ f _ => template_reader_free_neutral f
 | tProj _ _ _ _ c => template_reader_free_neutral c
 | _ => false
 end.

Lemma template_reader_free_neutral_spine h args :
 template_reader_free_neutral (mkApps h args) = template_reader_free_neutral h.
Proof. revert h. induction args; intro h; [reflexivity|]. cbn [mkApps]. now rw IHargs. Qed.

Definition template_reader_free_type_head (t : term) : bool :=
 match t with
 | tSort _ | tProd _ _ _ _ _ | tInd _ _ _ => true
 | _ => template_reader_free_neutral t
 end.

Section ReaderFreeHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma template_reader_free_neutral_progress Γ t (normal : C.whne Σ Γ t) :
 template_reader_free_neutral t = true -> forall args,
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (Ast.mkApps (trans t) args) = Some (Ast.mkApps (trans t) args)).
Proof.
 change (match C.nj_whne Γ t return Type with
 | C.nj_whne Γ t => template_reader_free_neutral t = true -> forall args,
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (Ast.mkApps (trans t) args) = Some (Ast.mkApps (trans t) args))
 | _ => unit end).
 induction normal; cbn [template_reader_free_neutral]; try exact tt;
   try (intros bad; discriminate bad).
 all: try (rw template_reader_free_neutral_spine; intros bad; discriminate bad).
 - intros _ args. destruct (nth_error Γ0 i) as [d|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   exact (template_assumption_spine_eventually (declarations := declarations) universes Γ0 i d args selected empty).
 - intros _ args. exact (template_axiom_spine_eventually wfΣ translated universes Γ0 c u decl args d e).
 - intros free args. cbn [trans]. rw AstUtils.mkApps_app.
   exact (IHnormal free (trans a :: args)).
 - intros free args.
   exact (template_projection_spine_eventually (Σ := Σ) (declarations := declarations)
     universes Γ0 p u pars s c args normal (IHnormal free [])).
Qed.
Lemma template_reader_free_type_progress Γ A n s
 (normal : C.deep_type_whnf Σ Γ A n s)
 (free : template_reader_free_type_head A = true) :
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans A) = Some (trans A)).
Proof.
 unfold C.deep_type_whnf in normal. depelim normal.
 - exists 1. intros [|fuel] enough; [lia|reflexivity].
 - exists 1. intros [|fuel] enough; [lia|reflexivity].
 - exists 2. intros [|[|fuel]] enough; try lia.
   exact (template_whnf_inductive universes fuel Γ i u args).
 - refine (template_reader_free_neutral_progress Γ A normal1 _ []).
   destruct A; cbn [template_reader_free_type_head] in free; try exact free.
   all: exfalso; eauto using deep_whne_not_sort, deep_whne_not_product, deep_whne_not_ind.
Qed.
End ReaderFreeHeads.

Section QueryProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma template_query_head_unique {Γ A B sa sb}
 (left : template_type_query (Σ := Σ) Γ A sa) (right : template_type_query (Σ := Σ) Γ B sb)
 (prefix : C.whred Σ Γ A B) : query_head left = query_head right.
Proof.
 exact (PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
   (template_query_steps left) (template_query_head_normal left)
   (PCUICNormalComplete.whred_trans prefix (template_query_steps right)) (template_query_head_normal right)).
Qed.

(** The certificates may have been obtained independently. Determinism
    aligns their endpoints before transferring the computational bound. *)
Lemma template_query_progress_prefix {Γ A B sa sb}
 (left : template_type_query (Σ := Σ) Γ A sa) (right : template_type_query (Σ := Σ) Γ B sb)
 (prefix : C.whred Σ Γ A B)
 (compute_prefix : forall raw,
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans B) = Some raw) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) = Some raw)) :
 template_query_complete declarations universes (template_pack_query right) ->
 template_query_complete declarations universes (template_pack_query left).
Proof.
 intro ready. change (eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans A) = Some (trans (query_head left)))).
 rw (template_query_head_unique left right prefix). exact (compute_prefix _ ready).
Qed.

Lemma template_query_progress_stable {Γ A s} (query : template_type_query (Σ := Σ) Γ A s)
 (normal : C.whnf Σ Γ A) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) = Some (trans A)) ->
 template_query_complete declarations universes (template_pack_query query).
Proof.
 intro ready.
 pose proof (same := PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
   (template_query_steps query) (template_query_head_normal query) (C.dn_red_refl Σ Γ A) normal).
 change (eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans A) = Some (trans (query_head query)))).
 now rw same.
Qed.

Lemma template_query_sort_progress {Γ s r} (query : template_type_query (Σ := Σ) Γ (tSort s) r) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query (C.dn_whnf_sort Σ Γ s)).
 exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_query_product_progress {Γ na sa sb A B r}
 (query : template_type_query (Σ := Σ) Γ (tProd na sa sb A B) r) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query (C.dn_whnf_prod Σ Γ na sa sb A B)).
 exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_query_inductive_progress {Γ ind u args r}
 (query : template_type_query (Σ := Σ) Γ (tInd ind u args) r) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query (C.dn_whnf_ind Σ Γ ind u args)).
 exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Qed.

Lemma template_query_assumption_progress {Γ i d r}
 (query : template_type_query (Σ := Σ) Γ (tRel i) r)
 (selected : nth_error Γ i = Some d) (assumption : d.(decl_body) = None) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query).
 - apply C.dn_whnf_ne. apply C.dn_whne_rel. now rw selected /= assumption.
 - exists 1. intros [|fuel] enough; [lia|].
   exact (template_whnf_trans_assumption declarations universes fuel Γ i d selected assumption).
Qed.

Context (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Lemma template_query_axiom_progress {Γ kn u cb r}
 (query : template_type_query (Σ := Σ) Γ (tConst kn u) r)
 (declared : declared_constant Σ kn cb) (axiom : cb.(cst_body) = None) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query).
 - apply C.dn_whnf_ne. exact (C.dn_whne_const Σ Γ kn u cb declared axiom).
 - exists 1. intros [|fuel] enough; [lia|].
   exact (template_whnf_trans_axiom wfΣ translated universes fuel Γ kn u cb declared axiom).
Qed.
Lemma template_query_reader_free_progress {Γ A s}
 (query : template_type_query (Σ := Σ) Γ A s)
 (steps : template_head_contractions Σ Γ A query.(query_head))
 (free : template_reader_free_type_head query.(query_head) = true) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_head_contractions_eventually wfΣ translated universes steps).
 exact (template_reader_free_type_progress wfΣ translated universes Γ _ _ _ query.(query_normal) free).
Qed.

Lemma template_query_primitive_step_progress {Γ A B sa sb}
 (left : template_type_query (Σ := Σ) Γ A sa) (right : template_type_query (Σ := Σ) Γ B sb)
 (step : template_head_contraction Σ Γ A B) (certified : C.whred1 Σ Γ A B) :
 template_query_complete declarations universes (template_pack_query right) ->
 template_query_complete declarations universes (template_pack_query left).
Proof.
 intro ready.
 apply (template_query_progress_prefix left right (C.dn_red_step Σ Γ A B B certified (C.dn_red_refl Σ Γ B))).
 - intros raw continued.
   refine (template_head_contractions_eventually wfΣ translated universes _ raw continued).
   econstructor; [exact step|constructor].
 - exact ready.
Qed.
End QueryProgress.

From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder.
Section QueryOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Removing a head step keeps the endpoint normalization. This uses the
    original certificates, so it does not compare a freshly chosen witness
    against its parent. *)
Lemma template_query_residual_decreases Γ A B H s n
 (sortedA : typing Σ Γ A (tSort s)) (sortedB : typing Σ Γ B (tSort s))
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B H) (stopped : C.whnf Σ Γ H)
 (convertedA : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (convertedB : cumulSpec0 typing Σ Γ Conv B H (tSort s))
 (normal : C.deep_type_whnf Σ Γ H n s) :
 let parent : template_type_query (Σ := Σ) Γ A s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ A H s sortedA
        (C.dn_red_step Σ Γ A B H step tail) stopped convertedA;
      query_normal := normal |} in
 let residual : template_type_query (Σ := Σ) Γ B s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ B H s sortedB tail stopped convertedB;
      query_normal := normal |} in
 comparison_certificate_lt
   (pack_comparison_certificate (template_query_certificate residual))
   (pack_comparison_certificate (template_query_certificate parent)).
Proof.
 unfold comparison_certificate_lt.
 cbv beta iota zeta delta [template_query_certificate pack_comparison_certificate
   comparison_certificate_size certified_derivation_size C.certified_derivation_rec
   query_head query_form query_reduction query_normal projT1 projT2].
 lia.
Qed.
End QueryOrder.
