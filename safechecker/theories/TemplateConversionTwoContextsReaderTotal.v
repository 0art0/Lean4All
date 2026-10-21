(* Distributed under the terms of the MIT license. *)
(** Initial type and sort inference on established PCUIC sources. Source
    syntax controls inference; the joint theorem supplies type exposure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICSize
 PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
 PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses PCUICAlphaAdmissible
 PCUICAnnotatedSpine PCUICContextSubst PCUICClosedTyp PCUICLiftSubst PCUICSubstitution PCUICCases PCUICGlobalEnv PCUICCtxInst PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalSound PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTranslation TemplateConversionContexts TemplateConversionTypeOrigins
 TemplateConversionRank TemplateConversionPartialOrder TemplateConversionPrincipalOrder
 PartialFixpointGraph TemplateConversionBlock TemplateConversionReaderPlan TemplateConversionInferenceSoundness TemplateConversionEnvironment TemplateConversionGlobalSoundness
 TemplateConversionSyntactic TemplateConversionVariables TemplateConversionCase TemplateConversionProjection TemplateConversionTelescope
 TemplateConversionPartialHeadProgress TemplateConversionPartialReaderProgress
 TemplateConversionPartialReduction TemplateConversionPartialGraph TemplateConversionLocalModel
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsInference
 TemplateConversionTwoContextsReader TemplateConversionTwoContextsLocalModel
 TemplateConversionTwoContextsJoint TemplateConversionTwoContextsTotal.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Operations.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Lemma template_split_sort_read Γ A X s
 (read : graph body (split_local (request_infer Γ A)) (Some X))
 (exposed : graph body (split_local (request_whnf Γ X)) (Some (Ast.tSort s))) :
 graph body (split_local (request_sort Γ A)) (Some s).
Proof.
 apply (orec_returns_graph body (split_local (request_sort Γ A))).
 change (exec (TemplatePartial.step declarations universes (request_sort Γ A)) (Some s)).
 cbn [TemplatePartial.step].
 eapply template_split_import_action_bind; [apply template_split_import_infer; exact read|].
 eapply template_split_import_action_bind; [apply template_split_import_head; exact exposed|constructor].
Qed.

Lemma template_split_apply_type_prefix Γ A B args C
 (nonempty : args <> [])
 (prefix : forall H, graph body (split_local (request_whnf Γ B)) (Some H) ->
   graph body (split_local (request_whnf Γ A)) (Some H))
 (continued : exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ B args) (Some C)) :
 exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ A args) (Some C).
Proof.
 destruct args as [|a args]; [contradiction|]. cbn [TemplatePartial.p_apply_type] in continued |- *.
 destruct (template_split_import_action_bind_inv declarations universes _ _ _ continued)
   as [[failed impossible]|[H [read rest]]]; [discriminate impossible|].
 destruct H; try (apply (orec_returns_ret_inv body) in rest; discriminate rest).
 eapply template_split_import_action_bind.
 - apply template_split_import_head, prefix.
   exact (template_split_import_call_inv declarations universes (request_whnf Γ B) _ read).
 - exact rest.
Qed.

Lemma template_split_apply_telescope tel : forall s T σ args C Γ,
 template_source_telescope tel s T σ args = Some C ->
 exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
   (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args)) (Some (trans C)).
Proof.
 induction tel as [|[na [value|] A sa] tel ih]; intros s T σ args C Γ computed;
   destruct args as [|a args].
 all: try solve [cbn [template_source_telescope] in computed; injection computed as <-; constructor].
 - discriminate computed.
 - rw template_telescope_product_cons.
   cbn [mkProd_or_LetIn subst0 subst trans].
   eapply template_split_apply_type_prefix; [discriminate| |].
   + intros H exposed. apply template_split_whnf_step.
     cbn [TemplatePartial.whnf_step]. apply template_split_import_head.
     exact exposed.
   + change (exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
       (Ast.subst0 [trans (subst0 σ value)] (trans (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))))
       (map trans (a :: args))) (Some (trans C))).
     rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [subst0 σ value] 0).
     rw /subst1 -(subst_app_simpl [subst0 σ value] σ 0).
     exact (ih s T (subst0 σ value :: σ) (a :: args) C Γ computed).
 - rw template_telescope_product_cons.
   cbn [mkProd_or_LetIn subst0 subst trans map].
   eapply template_split_apply_type_cons.
   + apply (template_generic_whnf_leaf declarations universes
       (model := template_split_local_model declarations universes)); exact I.
   + rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [a] 0).
     rw /subst1 -(subst_app_simpl [a] σ 0).
     exact (ih s T (a :: σ) args C Γ computed).
Qed.
End Operations.

Section Totality.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Theorem template_split_type_head_total Γ A s (sorted : typing Σ Γ A (tSort s)) :
 {H : term & cumulSpec0 typing Σ Γ Conv A H (tSort s) * C.whnf Σ Γ H *
   graph body (split_local (request_whnf (trans_local Γ) (trans A))) (Some (trans H))}.
Proof.
 pose (query := template_query_of_typing wfΣ hNorm Γ A s sorted).
 pose (task := {| head_task_end := query.(query_head); head_task_red := template_query_steps query;
   head_task_stop := template_query_head_normal query |}).
 assert (supported : ∥ {evidence & template_principal_represents
   (principal_core (partial_evaluation (task_head Γ A task))) evidence} ∥).
 { apply sq. exists (template_task_forest (task_head Γ A task), template_task_syntax (task_head Γ A task)). reflexivity. }
 pose proof (template_split_joint_induction wfΣ hInj hNorm hComparison translated
   (principal_core (partial_evaluation (task_head Γ A task))) supported) as progress.
 exists query.(query_head). split; [split|].
 - exact (template_query_conversion query).
 - exact (template_query_head_normal query).
 - exact (progress _ sorted).
Qed.

Definition template_split_reader_complete Γ t : Type :=
 {X : term & typing Σ Γ t X * graph body
   (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}.
Definition template_split_sort_complete Γ A : Type :=
 {s : sort & typing Σ Γ A (tSort s) * graph body
   (split_local (request_sort (trans_local Γ) (trans A))) (Some s)}.

Lemma template_split_reader_sort {Γ A s} (typed : typing Σ Γ A (tSort s))
 (reader : template_split_reader_complete Γ A) : template_split_sort_complete Γ A.
Proof.
 destruct reader as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (template_split_type_head_total _ _ _ sortedX) as [H [[converted normal] exposed]].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred
   (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
 pose proof (at_sx := conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedX).
 assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sx)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|now apply cumul_Sym|exact converted]. }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [target [shape sorts]]. subst H.
 exists target. split.
 - eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - exact (template_split_sort_read declarations universes _ _ _ _ read exposed).
Qed.

Lemma template_split_reader_expose {Γ t A} (typed : typing Σ Γ t A)
 (reader : template_split_reader_complete Γ t) :
 {X : term & {H : term & {sx : sort &
   typing Σ Γ t X * typing Σ Γ X (tSort sx) *
   cumulSpec0 typing Σ Γ Conv X H (tSort sx) * C.whnf Σ Γ H *
   graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X))) (Some (trans H))}}}.
Proof.
 destruct reader as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (template_split_type_head_total _ _ _ sortedX) as [H [[converted normal] exposed]].
 exists X, H, sx. exact (((((inferred, sortedX), converted), normal), read), exposed).
Qed.

Lemma template_split_reader_product {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B)) (reader : template_split_reader_complete Γ f) :
 {X : term & {na' : aname & {sa' : sort & {sb' : sort & {A' : term & {B' : term &
   typing Σ Γ f (tProd na' sa' sb' A' B') *
   graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X)))
     (Some (trans (tProd na' sa' sb' A' B')))}}}}}}.
Proof.
 destruct (template_split_reader_expose typed reader) as [X [H [sx [[[[[inferred sortedX] converted] normal] read] exposed]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) H (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B H sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [na' [sa' [sb' [A' [B' [shape rest]]]]]]. subst H.
 exists X, na', sa', sb', A', B'. split; [split; [|exact read]|exact exposed].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma template_split_reader_inductive {Γ c ind u args}
 (typed : typing Σ Γ c (tInd ind u args)) (reader : template_split_reader_complete Γ c) :
 {X : term & {v : Instance.t & {bs : list term &
   typing Σ Γ c (tInd ind v bs) *
   graph body (split_local (request_infer (trans_local Γ) (trans c))) (Some (trans X)) *
   graph body (split_local (request_whnf (trans_local Γ) (trans X))) (Some (trans (tInd ind v bs)))}}}.
Proof.
 destruct (template_split_reader_expose typed reader) as [X [H [sx [[[[[inferred sortedX] converted] normal] read] exposed]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u args) H (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u args H si sx si
   (C.dn_whnf_ind Σ Γ ind u args) normal sortedI (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [v [bs [md [id [shape rest]]]]]. subst H.
 exists X, v, bs. split; [split; [|exact read]|exact exposed].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.


Lemma template_split_reader_immediate Γ t
 (immediate : template_partial_immediate_reader (trans t))
 (reader : template_reader_complete Σ declarations universes Γ t) : template_split_reader_complete Γ t.
Proof.
 destruct reader as [X [typed [bound complete]]]. exists X. split; [exact typed|].
 exact (template_split_immediate_inference declarations universes _ _ _ bound immediate
   (complete bound (Nat.le_refl bound))).
Qed.

Lemma template_split_inductive_reader_total Γ ind inst args A
 (typed : typing Σ Γ (tInd ind inst args) A) : template_split_reader_complete Γ (tInd ind inst args).
Proof.
 destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent) as [telescopeWf sortWf].
 pose proof (bodySorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
   (subst_instance inst id.(ind_sort)) telescopeWf sortWf).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_apply_type_typed_with_result wfΣ declarations universes Γ _ _ _ args instances aritySorted)
   as [X [types [computed rest]]].
 change (cumulSpec0 typing Σ Γ Conv X (tSort (subst_instance inst id.(ind_sort)))
   (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
 assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|now apply cumul_Sym].
 - cbn [trans]. eapply template_split_infer_mkApps.
   + apply (template_split_immediate_inference declarations universes (trans_local Γ)
       (trans (tInd ind inst [])) _ 2 I).
     exact (template_infer_inductive_spine wfΣ translated universes 0 Γ ind inst [] md id declared).
   + rw (template_inductive_arity wfΣ declared).
     pose proof (applied := template_split_apply_telescope declarations universes
       (List.rev (ind_telescope md id inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

Lemma template_split_constructor_reader_total Γ ind k inst args A
 (typed : typing Σ Γ (tConstruct ind k inst args) A) : template_split_reader_complete Γ (tConstruct ind k inst args).
Proof.
 destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
 pose proof (bodySorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
 pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
 destruct (template_apply_type_typed_with_result wfΣ declarations universes Γ _ _ _ args instances aritySorted)
   as [X [types [computed rest]]].
 rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
 assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
 { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
 exists X. split.
 - eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|now apply cumul_Sym].
 - cbn [trans]. eapply template_split_infer_mkApps.
   + apply (template_split_immediate_inference declarations universes (trans_local Γ)
       (trans (tConstruct ind k inst [])) _ 2 I).
     exact (template_infer_constructor_arguments wfΣ translated universes 0 Γ ind k inst [] md id cd declared consistent).
   + rw (template_constructor_arity wfΣ declared).
     pose proof (applied := template_split_apply_telescope declarations universes
       (List.rev (cstr_telescope ind md cd inst)) _ _ [] args X Γ computed).
     now rw rev_involutive subst_empty in applied.
Qed.

(** Inference recurses only into source subterms. The normalization calls
    needed to expose their inferred types have already been proved total. *)
Theorem template_split_reader_total t : forall Γ A, typing Σ Γ t A -> template_split_reader_complete Γ t.
Proof.
 revert t. refine (well_founded_induction_type (well_founded_ltof term size) _ _).
 intros t ih Γ T typed. pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim]; try contradiction.
 - apply template_split_reader_immediate; [exact I|exact (template_rel_reader_complete wfΣ declarations universes typed)].
 - apply template_split_reader_immediate; [exact I|exact (template_sort_reader_complete wfΣ declarations universes typed)].
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (template_split_reader_sort domain (ih A ltac:(unfold ltof; cbn; lia) Γ _ domain))
     as [readA [typedA completeA]].
   destruct (template_split_reader_sort codomain (ih B ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ codomain))
     as [readB [typedB completeB]].
   exists (tSort (Sort.sort_of_product readA readB)). split.
   + exact (template_product_retyping wfΣ hInj hNorm domain relevance codomain typedA typedB).
   + apply (orec_returns_graph body (split_local (request_infer _ _))).
     change (exec (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tProd na sa sb A B))) (Some (trans (tSort (Sort.sort_of_product readA readB))))).
     cbn [trans TemplatePartial.p_infer_step].
     eapply template_split_import_action_bind; [apply template_split_import_sort; exact completeA|].
     eapply template_split_import_action_bind.
     * apply template_split_import_sort. rw -(trans_local_assumption na sa A Γ). exact completeB.
     * constructor.
 - destruct (inversion_tLambda typed) as [judge [cached typedBody]].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ typedBody) as [X [inferred read]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   exists (tProd na sa sX A X). split.
   + exact (template_lambda_retyping wfΣ hInj hNorm domain relevance cached typedBody sortedX inferred).
   + apply (orec_returns_graph body (split_local (request_infer _ _))).
     change (exec (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tLambda na sa sb A B b))) (Some (trans (tProd na sa sX A X)))).
     cbn [trans TemplatePartial.p_infer_step TemplatePartial.action_map].
     eapply template_split_import_action_bind.
     * apply template_split_import_infer. rw -(trans_local_assumption na sa A Γ). exact read.
     * constructor.
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached typedBody]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vdef na sa a A) _ typedBody) as [X [inferred read]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   exists (subst0 [a] X). split.
   + exact (template_let_retyping wfΣ hInj hNorm domain relevance value cached typedBody sortedX inferred).
   + apply (orec_returns_graph body (split_local (request_infer _ _))).
     change (exec (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
       TemplatePartial.infer (trans_local Γ) (trans (tLetIn na sa a A b B))) (Some (trans (subst0 [a] X)))).
     cbn [trans TemplatePartial.p_infer_step TemplatePartial.action_map].
     eapply template_split_import_action_bind.
     * apply template_split_import_infer. rw -(trans_local_definition na sa a A Γ). exact read.
     * rw trans_subst. constructor.
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (template_split_reader_product function (ih f ltac:(unfold ltof; cbn; lia) Γ _ function))
     as [X [na' [sa' [sb' [A' [B' [[newFunction read] exposed]]]]]]].
   exists (subst0 [a] B'). split.
   + exact (template_application_retyping wfΣ hInj function argument newFunction).
   + cbn [trans]. rw trans_subst. eapply template_split_infer_mkApp; eassumption.
 - apply template_split_reader_immediate; [exact I|exact (template_constant_reader_complete wfΣ translated universes typed)].
 - exact (template_split_inductive_reader_total _ _ _ _ _ typed).
 - exact (template_split_constructor_reader_total _ _ _ _ _ _ typed).
 - apply template_split_reader_immediate; [eexists; reflexivity|exact (template_case_reader_complete wfΣ translated universes typed)].
 - destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   destruct (template_split_reader_inductive scrutinee (ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee))
     as [X [v [args [[newScrutinee read] exposed]]]].
   destruct (template_projection_retyping wfΣ hInj typed declared newScrutinee) as [count inferred].
   exists (subst0 (c :: List.rev args) pd.(proj_type)@[v]). split; [exact inferred|].
   eapply template_split_infer_projection; eassumption.
 - apply template_split_reader_immediate; [exact I|exact (template_fix_reader_complete wfΣ declarations universes typed)].
 - apply template_split_reader_immediate; [exact I|exact (template_cofix_reader_complete wfΣ declarations universes typed)].
Qed.

Theorem template_split_sort_total {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 template_split_sort_complete Γ A.
Proof. exact (template_split_reader_sort typed (template_split_reader_total _ _ _ typed)). Qed.

Corollary template_split_reader_defined {Γ t A} (typed : ∥ typing Σ Γ t A ∥) :
 defined (template_split_run declarations universes (split_local (request_infer (trans_local Γ) (trans t)))).
Proof.
 destruct typed as [typed]. destruct (template_split_reader_total _ _ _ typed) as [X [inferred computed]].
 exact (proj1 (template_split_graph_value declarations universes _ _ computed)).
Qed.

Corollary template_split_sort_defined {Γ A s} (typed : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (template_split_run declarations universes (split_local (request_sort (trans_local Γ) (trans A)))).
Proof.
 destruct typed as [typed]. destruct (template_split_sort_total typed) as [r [inferred computed]].
 exact (proj1 (template_split_graph_value declarations universes _ _ computed)).
Qed.
End Totality.
