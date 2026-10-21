(* Distributed under the terms of the MIT license. *)
(** Worker and term agreement, weak-head simulation and the verdict theorems of the fuelled checker.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionReaderProgress] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp PCUICInduction PCUICSize.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateMetadataCompleteness.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
Module TemplateConversionReaderProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** * Eventual type inference from eventual type-head evaluation

    The exposed type is fixed before its fuel bound is chosen. Source-size
    induction handles all term constructors; reduction is needed only for
    types, through [type_heads]. This is a component of the termination
    argument, not an unconditional termination theorem for conversion. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import PCUICInduction PCUICSize.
Module C := TypingCertificates.

(** A fixed exposed type and a bound shared by all later evaluations. *)
Definition template_type_head_complete {cf : checker_flags} (Σ : global_env_ext)
 declarations universes Γ A s : Type :=
 ∑ H, (cumulSpec0 typing Σ Γ Conv A H (tSort s) * C.whnf Σ Γ H) *
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) = Some (trans H)).

Section HeadProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma template_type_head_sort {Γ s r} (typed : typing Σ Γ (tSort s) (tSort r)) :
 template_type_head_complete Σ declarations universes Γ (tSort s) r.
Proof.
 exists (tSort s). split.
 - exact (cumul_Refl typing Σ Γ Conv _ _ typed, C.dn_whnf_sort Σ Γ s).
 - exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_type_head_product {Γ na sa sb A B r}
 (typed : typing Σ Γ (tProd na sa sb A B) (tSort r)) :
 template_type_head_complete Σ declarations universes Γ (tProd na sa sb A B) r.
Proof.
 exists (tProd na sa sb A B). split.
 - exact (cumul_Refl typing Σ Γ Conv _ _ typed, C.dn_whnf_prod Σ Γ na sa sb A B).
 - exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_type_head_inductive {Γ ind u args r}
 (typed : typing Σ Γ (tInd ind u args) (tSort r)) :
 template_type_head_complete Σ declarations universes Γ (tInd ind u args) r.
Proof.
 exists (tInd ind u args). split.
 - exact (cumul_Refl typing Σ Γ Conv _ _ typed, C.dn_whnf_ind Σ Γ ind u args).
 - exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Qed.

(** Finite source head contractions transfer the bound of the exposed type.
    The returned head and its normalization certificate are preserved. *)
Lemma template_type_head_prefix {Γ A B r}
 (typed : typing Σ Γ A (tSort r)) (steps : template_head_contractions Σ Γ A B) :
 template_type_head_complete Σ declarations universes Γ B r ->
 template_type_head_complete Σ declarations universes Γ A r.
Proof.
 intros [H [[converted normal] exposed]]. exists H. split.
 - split; [|exact normal].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)| |exact converted].
   exact (template_head_contractions_sound wfΣ hInj steps _ typed).
 - exact (template_head_contractions_eventually wfΣ translated universes steps _ exposed).
Qed.
End HeadProgress.

Section ReaderProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Hypothesis type_heads : forall Γ A s, typing Σ Γ A (tSort s) ->
 template_type_head_complete Σ declarations universes Γ A s.

Lemma template_reader_head_progress {Γ t A}
 (typed : typing Σ Γ t A)
 (reader : template_reader_complete Σ declarations universes Γ t) :
 ∑ X H sx, (typing Σ Γ t X * typing Σ Γ X (tSort sx) *
   cumulSpec0 typing Σ Γ Conv X H (tSort sx) * C.whnf Σ Γ H) *
   (eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans H))).
Proof.
 destruct reader as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (type_heads _ _ _ sortedX) as [H [[converted normal] exposed]].
 exists X, H, sx. exact ((((inferred, sortedX), converted), normal), (read, exposed)).
Qed.

Lemma template_reader_sort_progress {Γ A s}
 (typed : typing Σ Γ A (tSort s))
 (reader : template_reader_complete Σ declarations universes Γ A) :
 template_sort_complete Σ declarations universes Γ A.
Proof.
 destruct (template_reader_head_progress typed reader) as [X [H [sx [[[[inferred sortedX] converted] normal] [read exposed]]]]].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred
   (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
 pose proof (at_sx := conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedX).
 assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sx)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|now apply cumul_Sym|exact converted]. }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [target [shape sorts]].
 subst H. exact (template_sort_complete_from_reader wfΣ declarations universes Γ A X target sx inferred converted read exposed).
Qed.

Lemma template_reader_product_progress {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B))
 (reader : template_reader_complete Σ declarations universes Γ f) :
 ∑ X na' sa' sb' A' B', typing Σ Γ f (tProd na' sa' sb' A' B') *
   (eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans f) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) =
      Some (trans (tProd na' sa' sb' A' B')))).
Proof.
 destruct (template_reader_head_progress typed reader) as [X [H [sx [[[[inferred sortedX] converted] normal] [read exposed]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) H (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B H sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [na' [sa' [sb' [A' [B' [shape rest]]]]]]. subst H.
 exists X, na', sa', sb', A', B'. split; [|exact (read, exposed)].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma template_reader_inductive_progress {Γ c ind u args}
 (typed : typing Σ Γ c (tInd ind u args))
 (reader : template_reader_complete Σ declarations universes Γ c) :
 ∑ X u' args', typing Σ Γ c (tInd ind u' args') *
   (eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans c) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans (tInd ind u' args')))).
Proof.
 destruct (template_reader_head_progress typed reader) as [X [H [sx [[[[inferred sortedX] converted] normal] [read exposed]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u args) H (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u args H si sx si
   (C.dn_whnf_ind Σ Γ ind u args) normal sortedI (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [u' [args' [md [id [shape rest]]]]]. subst H.
 exists X, u', args'. split; [|exact (read, exposed)].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Theorem template_reader_progress t : forall Γ T, typing Σ Γ t T ->
 template_reader_complete Σ declarations universes Γ t.
Proof.
 revert t. refine (well_founded_induction_type (well_founded_ltof term size) _ _).
 intros t ih Γ T typed.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim]; try contradiction.
 - exact (template_rel_reader_complete wfΣ declarations universes typed).
 - exact (template_sort_reader_complete wfΣ declarations universes typed).
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   pose proof (readA := ih A ltac:(unfold ltof; cbn; lia) Γ _ domain).
   pose proof (readB := ih B ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ codomain).
   exact (template_product_reader_complete wfΣ hInj hNorm declarations universes domain relevance codomain
     (template_reader_sort_progress domain readA) (template_reader_sort_progress codomain readB)).
 - destruct (inversion_tLambda typed) as [judge [cached body]].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   exact (template_lambda_reader_complete wfΣ hInj hNorm declarations universes domain relevance cached body
     (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ body)).
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached body]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   exact (template_let_reader_complete wfΣ hInj hNorm declarations universes domain relevance value cached body
     (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vdef na sa a A) _ body)).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   pose proof (read_f := ih f ltac:(unfold ltof; cbn; lia) Γ _ function).
   destruct (template_reader_product_progress function read_f) as [X [na' [sa' [sb' [A' [B' [new_function [read exposed]]]]]]]].
   exact (template_application_reader_complete wfΣ hInj declarations universes function argument new_function read exposed).
 - exact (template_constant_reader_complete wfΣ translated universes typed).
 - exact (template_inductive_reader_complete wfΣ translated universes typed).
 - exact (template_constructor_reader_complete wfΣ translated universes typed).
 - exact (template_case_reader_complete wfΣ translated universes typed).
 - destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   pose proof (read_c := ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee).
   destruct (template_reader_inductive_progress scrutinee read_c) as [X [v [args [new_scrutinee [read exposed]]]]].
   exact (template_projection_reader_complete wfΣ translated universes hInj
     typed declared new_scrutinee read exposed).
 - exact (template_fix_reader_complete wfΣ declarations universes typed).
 - exact (template_cofix_reader_complete wfΣ declarations universes typed).
Qed.

Theorem template_sort_progress {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 template_sort_complete Σ declarations universes Γ A.
Proof. exact (template_reader_sort_progress typed (template_reader_progress _ _ _ typed)). Qed.
End ReaderProgress.
End TemplateConversionReaderProgress.

(** * [TemplateConversionWorkerPositive] *)
From MetaRocq.SafeChecker Require TemplateElaborationCompleteness PCUICConversionCongruence TemplateConversionAgreements.
Module TemplateConversionWorkerPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for weak-head comparison steps. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.

Definition template_compare_ready_heads (universes : template_universe_comparison)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool) Γ t u : option bool :=
 match t,u with
 | Ast.tSort s,Ast.tSort r => universes.(template_sort_compare) s r
 | Ast.tProd na A B,Ast.tProd nb C D =>
   if eqb na.(binder_relevance) nb.(binder_relevance) then
   template_and (template_compare_types compare Γ A C)
     (fun _ => template_compare_types compare (Ast.Env.vass na A :: Γ) B D)
   else Some false
 | _,_ => neutral Γ t u
 end.

Section CompareReadyHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Lemma template_compare_ready_sorts {Γ sa sb T U}
 (left : typing Σ Γ (tSort sa) T) (right : typing Σ Γ (tSort sb) U)
 (computed : (template_constraint_universes Σ).(template_sort_compare) sa sb = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tSort sa) (tSort sb) T ∥.
Proof.
 change (Some (normal_sort_eqb Σ sa sb) = Some true) in computed.
 injection computed as accepted. apply normal_sort_eqb_spec in accepted.
 apply sq. eapply conv_retarget; [|exact left].
 eapply cumul_Sort; [exact (typing_wf_local left)| | |exact accepted].
 - exact (conv_boundary_Sort_wf left).
 - exact (conv_boundary_Sort_wf right).
Qed.

Lemma template_compare_ready_products {Γ na nb sa sb sc sd A B C D T U}
 (left : typing Σ Γ (tProd na sa sb A B) T)
 (right : typing Σ Γ (tProd nb sc sd C D) U)
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans (tProd na sa sb A B)) (trans (tProd nb sc sd C D)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd nb sc sd C D) T ∥.
Proof.
 change ((if eqb na.(binder_relevance) nb.(binder_relevance) then
   template_and (template_compare_types compare (trans_local Γ) (trans A) (trans C))
     (fun _ => template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D))
   else Some false) = Some true) in computed.
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names; [|discriminate].
 apply ReflectEq.eqb_eq in names.
 destruct (template_compare_types compare (trans_local Γ) (trans A) (trans C))
   as [domains|] eqn:checked_domain; [|discriminate].
 destruct domains; [|discriminate].
 pose proof (inv_left := inversion_tProd (wfΣ := wfΣ) left).
 pose proof (inv_right := inversion_tProd (wfΣ := wfΣ) right).
 pose proof (domain_left := conv_boundary_vass_typ inv_left.1).
 pose proof (domain_right := conv_boundary_vass_typ inv_right.1).
 destruct (types _ _ _ _ _ domain_left domain_right checked_domain) as [domains].
 pose proof (domain_sorts := sort_of_type_unique wfΣ hNorm hInj
   (cumul_typing wfΣ _ Conv _ _ _ domains).2 domain_right).
 destruct (carry_binder (sq wfΣ) names domain_sorts (sq inv_left.1) (sq inv_right.1)
   (sq domains) (sq inv_right.2)) as [right_codom].
 destruct (types _ _ _ _ _ inv_left.2 right_codom computed) as [converted_codom].
 apply (proj2 (template_products_conversion_iff wfΣ hInj hNorm left right)).
 split; [exact names|]. split; [exact (sq domains)|].
 exact (sq converted_codom).
Qed.

Theorem template_compare_ready_heads_accepts {Γ t u T U}
 (left : typing Σ Γ t T) (right : typing Σ Γ u U)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
 remember (trans t) as rawt eqn:erasedt. remember (trans u) as rawu eqn:erasedu.
 destruct rawt; destruct rawu;
   try solve [eapply neutrals; [exact left|exact right|rw -erasedt; exact left_ready|
     rw -erasedu; exact right_ready|rw -erasedt -erasedu; exact computed]].
 - symmetry in erasedt, erasedu. apply template_trans_sort_inv in erasedt. apply template_trans_sort_inv in erasedu. subst t u.
   exact (template_compare_ready_sorts left right computed).
 - destruct (template_trans_product_inv _ _ _ _ (eq_sym erasedt)) as [sa [sb [A [B [[-> erasedA] erasedB]]]]].
   destruct (template_trans_product_inv _ _ _ _ (eq_sym erasedu)) as [sc [sd [C [D [[-> erasedC] erasedD]]]]].
   eapply template_compare_ready_products; [exact left|exact right|].
   cbn [trans]. now rw erasedA erasedB erasedC erasedD.
Qed.
End CompareReadyHeads.

Lemma template_compare_step_sorted_heads declarations universes head compare neutral
 Γ assigned parent_sort t u t' u'
 (assigned_head : head Γ (Ast.tSort assigned) = Some (Ast.tSort assigned))
 (left_head : head Γ t = Some t') (right_head : head Γ u = Some u') :
 template_compare_step declarations universes head compare neutral Γ
   (Ast.tSort assigned) parent_sort t u =
 template_compare_ready_heads universes compare neutral Γ t' u'.
Proof.
 unfold template_compare_step. rw assigned_head left_head right_head. reflexivity.
Qed.

Section CompareTypesAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Local Abbreviation neutral := (template_compare_neutral declarations universes n).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_worker_types_accepts {Γ t u sa sb}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (computed : template_compare_worker declarations universes (S n) (trans_local Γ)
   (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥.
Proof.
 rw template_compare_worker_step in computed.
 destruct n as [|m]; [discriminate computed|].
 assert (sort_head : template_whnf declarations universes (S m) (trans_local Γ) (Ast.tSort sa) = Some (Ast.tSort sa)) by reflexivity.
 destruct (template_whnf declarations universes (S m) (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw sort_head readt in computed. discriminate. }
 destruct (template_whnf declarations universes (S m) (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw sort_head readt readu in computed. discriminate. }
 rw (template_compare_step_sorted_heads _ _ _ _ _ _ _ _ _ _ _ _ sort_head readt readu) in computed.
 destruct (heads _ _ _ _ left readt) as [[t' [erasedt convertedt]]].
 destruct (heads _ _ _ _ right readu) as [[u' [erasedu convertedu]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 pose proof (readyt := template_whnf_head_ready _ _ _ _ _ _ readt).
 pose proof (readyu := template_whnf_head_ready _ _ _ _ _ _ readu).
 rw -erasedt in readyt. rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 destruct (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _
   (fun Δ A B sa sb l r c => types Δ A B sa sb l r
     (eq_trans (eq_sym (template_compare_types_at_sort declarations universes _ _ sa _ _)) c))
   neutrals typedt typedu readyt readyu computed) as [compared].
 apply sq. eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact convertedt|].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact compared|].
 eapply conv_retarget; [apply cumul_Sym; exact convertedu|].
 exact (cumul_typing wfΣ _ Conv _ _ _ compared).2.
Qed.
End CompareTypesAcceptance.

Section FunctionEtaAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variables (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis hInj : Property1 Σ.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_step_eta_accepts {Γ T t u na sa sb A B s parent_sort}
 (atT : typing Σ Γ t T)
 (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s))
 (left : typing Σ Γ t (tProd na sa sb A B))
 (right : typing Σ Γ u (tProd na sa sb A B))
 (exposed : head (trans_local Γ) (trans T) = Some (trans (tProd na sa sb A B)))
 (relevance : Sort.is_sprop parent_sort = Sort.is_sprop s)
 (computed : template_compare_step declarations universes head compare neutral
   (trans_local Γ) (trans T) parent_sort (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
 unfold template_compare_step in computed. rw exposed in computed.
 change (compare (trans_local (Γ ,, vass na sa A)) (trans B) parent_sort
     (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
     (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]) = Some true) in computed.
 rw -(template_trans_eta na sa sb A B t) -(template_trans_eta na sa sb A B u) in computed.
 pose proof (codom := (inversion_tProd (wfΣ := wfΣ) sorted).2).
 destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq left)) as [left_body].
 destruct (eta_expansion_typing (sq wfΣ) (sq sorted) (sq right)) as [right_body].
 pose proof (bodies := terms _ _ _ _ _ _ codom
   (eq_trans relevance (template_product_relevance wfΣ hInj sorted)) left_body right_body computed).
 destruct (eta_fun_conversion (sq wfΣ) (sq sorted) (sq left) (sq right) bodies) as [converted].
 exact (sq (conv_retarget (wfΣ := wfΣ) converted atT)).
Qed.
End FunctionEtaAcceptance.
End TemplateConversionWorkerPositive.

(** * [TemplateConversionTermPositive] *)
Module TemplateConversionTermPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for term comparison after weak-head evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.

Import TemplateConversionWorkerPositive TemplateConversionAgreements.TemplateConversionRecordTelescope.

Definition template_compare_observations declarations universes compare neutral Γ A t u : option bool :=
 let '(h,args) := AstUtils.decompose_app A in
 match h with
 | Ast.tInd ind inst =>
   match template_inductive declarations ind with
   | Some (md,id) => if template_eta_record id then
       match nth_error id.(Ast.Env.ind_ctors) 0 with
       | Some cd =>
         template_compare_telescope (compare Γ) [] (template_constructor_telescope ind inst md cd)
           (args ++ template_record_projections ind md.(Ast.Env.ind_npars) id.(Ast.Env.ind_projs) t)
           (args ++ template_record_projections ind md.(Ast.Env.ind_npars) id.(Ast.Env.ind_projs) u)
       | None => None
       end
     else template_compare_ready_heads universes compare neutral Γ t u
   | None => None end
 | Ast.tSort _ | Ast.tRel _ | Ast.tConst _ _ | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _
 | Ast.tFix _ _ =>
   template_compare_ready_heads universes compare neutral Γ t u
 | _ => None
 end.

Lemma template_compare_step_observations declarations universes head compare neutral
 Γ A s t u C t' u'
 (not_product : match C with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head Γ A = Some C) (left_head : head Γ t = Some t') (right_head : head Γ u = Some u') :
 template_compare_step declarations universes head compare neutral Γ A s t u =
 template_compare_observations declarations universes compare neutral Γ C t' u'.
Proof.
 unfold template_compare_step. rw type_head.
 destruct C; try contradiction; rw left_head right_head; reflexivity.
Qed.

Section ObservationsAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_observations_accepts {Γ C s t u}
 (sorted : typing Σ Γ C (tSort s)) (left : typing Σ Γ t C) (right : typing Σ Γ u C)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_observations declarations (template_constraint_universes Σ)
   compare neutral (trans_local Γ) (trans C) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u C ∥.
Proof.
 unfold template_compare_observations in computed.
 destruct (AstUtils.decompose_app (trans C)) as [h args] eqn:decomposed.
 destruct h; try discriminate computed;
   try solve [exact (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _ types neutrals
     left right left_ready right_ready computed)].
 destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [source_args [shape erased]].
 subst C.
 destruct (inversion_tInd sorted) as [md [id [context [declared [instance walk]]]]].
 destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
 rw lookup in computed.
 destruct (template_eta_record rawid) eqn:raw_record.
 - pose proof (record := eq_trans (eq_sym (template_translated_eta_record _ _ _ _ _ _ body)) raw_record).
   destruct (eta_record_inv record) as [cd [constructors [indices rest]]].
   assert (constructor : declared_constructor Σ (ind, 0) md id cd).
   { split; [exact declared|now rw constructors]. }
   rw (template_translated_inductive_constructors _ _ _ _ _ _ body) constructors in computed.
   cbn [map nth_error] in computed.
   rw -erased in computed.
   exact (template_record_walk_sound wfΣ compare constructor record left right block body terms computed).
 - exact (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _ types neutrals
     left right left_ready right_ready computed).
Qed.


Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis head_ready : forall Γ t raw, head Γ t = Some raw -> template_head_ready raw.

Theorem template_compare_step_nonproduct_accepts {Γ A C s t u parent_sort}
 (sorted : typing Σ Γ C (tSort s))
 (type_conversion : cumulSpec0 typing Σ Γ Conv A C (tSort s))
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (not_product : match trans C with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head (trans_local Γ) (trans A) = Some (trans C))
 (computed : template_compare_step declarations (template_constraint_universes Σ) head compare neutral
   (trans_local Γ) (trans A) parent_sort (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (head (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans C); try contradiction; rw readt in computed; discriminate. }
 destruct (head (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans C); try contradiction; rw readt readu in computed; discriminate. }
 rw (template_compare_step_observations _ _ _ _ _ _ _ _ _ _ _ _ _
   not_product type_head readt readu) in computed.
 destruct (heads _ _ _ _ left readt) as [[t' [erasedt convertedt]]].
 destruct (heads _ _ _ _ right readu) as [[u' [erasedu convertedu]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 assert (left_at_C : typing Σ Γ t' C) by (eapply type_Cumul; eassumption).
 assert (right_at_C : typing Σ Γ u' C) by (eapply type_Cumul; eassumption).
 pose proof (readyt := head_ready _ _ _ readt). rw -erasedt in readyt.
 pose proof (readyu := head_ready _ _ _ readu). rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 destruct (template_compare_observations_accepts sorted left_at_C right_at_C readyt readyu computed) as [compared].
 apply sq. eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact convertedt|].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |].
 - exact (conv_retarget (wfΣ := wfΣ) compared typedt).
 - eapply conv_retarget; [apply cumul_Sym; exact convertedu|exact typedu].
Qed.


Theorem template_compare_step_terms_accepts {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (head (trans_local Γ) (trans A)) as [rawC|] eqn:readA.
 2:{ unfold template_compare_step in computed. rw readA in computed. discriminate. }
 destruct (heads _ _ _ _ sorted readA) as [[C [erasedC convertedA]]].
 pose proof (typedC := (cumul_typing wfΣ _ Conv _ _ _ convertedA).2).
 rw -erasedC in readA.
 destruct (trans C) eqn:shape;
   try solve [eapply template_compare_step_nonproduct_accepts;
     [exact typedC|exact convertedA|exact left|exact right|rw shape; exact I|now rw shape|exact computed]].
 destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [D [E [[source erasedD] erasedE]]]]].
 subst C.
 assert (left_at_product : typing Σ Γ t (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 assert (right_at_product : typing Σ Γ u (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 eapply (template_compare_step_eta_accepts wfΣ declarations (template_constraint_universes Σ)
   head compare neutral hInj terms left typedC left_at_product right_at_product);
   [|reflexivity|exact computed].
 rw shape. exact readA.
Qed.
End ObservationsAcceptance.
End TemplateConversionTermPositive.

(** * [TemplateConversionPositiveSoundness] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.
Module TemplateConversionPositiveSoundness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Mutual soundness of direct Template evaluation and positive conversion verdicts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.

Import PCUICNormalComparisonInduction.
Import TemplateConversionTermPositive TemplateConversionWorkerPositive TemplateConversionAgreements.TemplateConversionNeutralPositive TemplateConversionAgreements.TemplateConversionEvaluation TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.

Record template_positive_sound_at {cf : checker_flags} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (fuel : nat) : Prop := {
 template_positive_heads : forall Γ t A raw, typing Σ Γ t A ->
   template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_head_origin Σ Γ t A raw ∥;
 template_positive_readers : forall Γ t A raw, typing Σ Γ t A ->
   template_infer declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_reader_origin Σ Γ t raw ∥;
 template_positive_sorts : forall Γ t A s, typing Σ Γ t A ->
   template_sort declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some s ->
   ∥ typing Σ Γ t (tSort s) ∥;
 template_positive_terms : forall Γ A s t u,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel)
     (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥;
 template_positive_types : forall Γ A B sa sb,
   typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
   template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel)
     (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥;
 template_positive_neutrals : forall Γ t u A B,
   typing Σ Γ t A -> typing Σ Γ u B ->
   template_head_ready (trans t) -> template_head_ready (trans u) ->
   template_compare_neutral declarations (template_constraint_universes Σ) fuel (trans_local Γ)
     (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥;
 template_positive_typed : forall Γ t u A B,
   typing Σ Γ t A -> typing Σ Γ u B ->
   template_compare_typed fuel (template_infer declarations (template_constraint_universes Σ) fuel)
     (template_sort declarations (template_constraint_universes Σ) fuel)
     (template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel))
     (trans_local Γ) (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥
}.

Section PositiveSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardCondition.GuardCheckerCorrect cf)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Let shortcuts fuel Γ t u A B (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ :=
 template_syntactic_sound wfΣ hInj hNorm hComparison guards compatible fuel Γ t u accepted A B left right.

Lemma template_compare_with_types_positive fuel {Γ t u sa sb}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (worker : template_compare_worker declarations universes fuel (trans_local Γ)
   (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥)
 (computed : template_compare_with fuel (template_compare_worker declarations universes fuel)
   (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥.
Proof.
 unfold template_compare_with in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ _ left right shortcut).
 - assert (relevant : Sort.is_sprop (Sort.super sa) = false) by (destruct sa; reflexivity).
   rw relevant in computed. exact (worker computed).
Qed.

Theorem template_conversion_positive_sound fuel : template_positive_sound_at Σ declarations fuel.
Proof.
 induction fuel as [|n [heads readers sorts terms types neutrals typed]].
 - assert (heads : forall Γ t A raw, typing Σ Γ t A ->
     template_whnf declarations universes 0 (trans_local Γ) (trans t) = Some raw ->
     ∥ template_head_origin Σ Γ t A raw ∥) by (intros; discriminate).
   assert (readers : forall Γ t A raw, typing Σ Γ t A ->
     template_infer declarations universes 0 (trans_local Γ) (trans t) = Some raw ->
     ∥ template_reader_origin Σ Γ t raw ∥) by (intros; discriminate).
   assert (sorts : forall Γ t A s, typing Σ Γ t A ->
     template_sort declarations universes 0 (trans_local Γ) (trans t) = Some s ->
     ∥ typing Σ Γ t (tSort s) ∥) by (intros; discriminate).
   assert (terms : forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     template_compare_with 0 (template_compare_worker declarations universes 0)
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
   { intros Γ A s t u sorted left right computed.
     eapply template_compare_with_accepts; [exact (shortcuts 0)|exact left|exact right|exact sorted| |exact computed].
     discriminate. }
   assert (types : forall Γ A B sa sb, typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
     template_compare_with 0 (template_compare_worker declarations universes 0)
       (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
     ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥).
   { intros Γ A B sa sb left right computed.
     eapply template_compare_with_types_positive; [exact left|exact right| |exact computed]. discriminate. }
   constructor; try assumption.
   + intros Γ t u A B left right ready_t ready_u computed.
     change ((if TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u) then Some true else None) = Some true) in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u)) eqn:shortcut; [|discriminate].
     exact (shortcuts _ _ _ _ _ _ left right shortcut).
   + intros Γ t u A B left right computed.
     exact (template_compare_typed_accepts wfΣ 0 _ _ _ (shortcuts 0) readers sorts types terms left right computed).
 - assert (worker : forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     template_compare_worker declarations universes (S n)
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
   { intros Γ A s t u sorted left right computed. rw template_compare_worker_step in computed.
     exact (template_compare_step_terms_accepts wfΣ hInj hNorm translated _ _
       (fun Δ X Y sx sy l r c => types Δ X Y sx sy l r
         (eq_trans (eq_sym (template_compare_types_at_sort declarations universes n _ sx _ _)) c))
       (fun Δ X sx rx x y sorted same l r c => terms Δ X sx x y sorted l r
         (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c))
       neutrals _ heads (template_whnf_head_ready declarations universes n) sorted left right computed). }
   assert (new_terms : forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     template_compare_with (S n) (template_compare_worker declarations universes (S n))
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
   { intros Γ A s t u sorted left right computed.
     eapply template_compare_with_accepts; [exact (shortcuts (S n))|exact left|exact right|exact sorted| |exact computed].
     exact (worker _ _ _ _ _ sorted left right). }
   assert (new_types : forall Γ A B sa sb, typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
     template_compare_with (S n) (template_compare_worker declarations universes (S n))
       (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
     ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥).
   { intros Γ A B sa sb left right computed.
     eapply template_compare_with_types_positive; [exact left|exact right| |exact computed].
     exact (template_compare_worker_types_accepts wfΣ hInj hNorm declarations n heads sorts types neutrals left right). }
   assert (new_heads : forall Γ t A raw, typing Σ Γ t A ->
     template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw ->
     ∥ template_head_origin Σ Γ t A raw ∥).
   { intros Γ t A raw left computed.
     exact (template_head_origin_step wfΣ hInj translated universes n heads terms left computed). }
   assert (new_readers : forall Γ t A raw, typing Σ Γ t A ->
     template_infer declarations universes (S n) (trans_local Γ) (trans t) = Some raw ->
     ∥ template_reader_origin Σ Γ t raw ∥).
   { intros Γ t A raw left computed.
     exact (template_reader_origin_step wfΣ hInj hNorm translated universes n heads readers sorts left computed). }
   assert (new_sorts : forall Γ t A s, typing Σ Γ t A ->
     template_sort declarations universes (S n) (trans_local Γ) (trans t) = Some s ->
     ∥ typing Σ Γ t (tSort s) ∥).
   { intros Γ t A s left computed.
     exact (template_sort_origin_step wfΣ universes n heads readers left computed). }
   constructor; try assumption.
   + intros Γ t u A B left right ready_t ready_u computed.
     exact (template_neutral_accepts_step wfΣ hInj hNorm translated n heads readers sorts terms types neutrals
       (shortcuts (S n)) left right ready_t ready_u computed).
   + intros Γ t u A B left right computed.
     exact (template_compare_typed_accepts wfΣ (S n) _ _ _ (shortcuts (S n)) new_readers new_sorts new_types new_terms left right computed).
Qed.


Corollary template_direct_acceptance_sound fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (template_conversion_positive_sound fuel) as [heads readers sorts terms types neutrals typed].
 exact (terms _ _ _ _ _ sorted left right computed).
Qed.

Corollary template_direct_acceptance_certified fuel {Γ A s t u}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some true) :
 conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted) = true.
Proof.
 apply isconv_term_view_iff.
 destruct left as [left], right as [right], sorted as [sorted].
 exact (template_direct_acceptance_sound fuel sorted left right computed).
Qed.
End PositiveSoundness.
End TemplateConversionPositiveSoundness.

(** * [TemplateConversionPositiveHeadAgreement] *)
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICSafeConversionView PCUICSafeConversionHeadComparison PCUICConstructorComparison.
From MetaRocq.PCUIC.Conversion Require PCUICConstructorObserver.
Module TemplateConversionPositiveHeadAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative head agreement at positive types. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.


Import TemplateConversionAgreements.TemplateConversionArgumentTypes TemplateConversionAgreements.TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.


Import TemplateConversionAgreements.TemplateConversionGlobalPositive.
Import PCUICSubstCongr.


Import TemplateConversionAgreements.TemplateConversionHeadAgreement PCUICSafeConversionView PCUICSafeConversionHeadComparison PCUICConstructorComparison.
Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification PCUICConstructorObserver.
Module C := TypingCertificates.
Section PositiveHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_positive_not_lambda {Γ t A s}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (positive : declarative_positive_type Σ Γ A) : isLambda t = false.
Proof.
 destruct t; try reflexivity. exfalso.
 pose proof (principal := template_source_head_typing wfΣ typed (head_Lambda Σ Γ na sA sB t1 t2 t3)).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sp sorted_product].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ principal typed sorted_product).
 destruct (positive_type_head (sq wfΣ) (sq positive)) as [[normalA] [not_product not_record]].
 destruct (property1_product_left hInj Γ Conv na sA sB t1 t2 A sp s sp
   (C.dn_whnf_prod Σ Γ na sA sB t1 t2) normalA sorted_product sorted types)
   as [na' [sa' [sb' [X [Y [shape rest]]]]]]. subst A. contradiction.
Qed.

Lemma template_whnf_high_tag_opaque {Γ t A s}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (positive : declarative_positive_type Σ Γ A)
 (normal : C.whnf Σ Γ t) (tag : 5 <= source_head_tag t) :
 ∥ declarative_opaque_head Σ Γ t ∥.
Proof.
 pose proof (not_lambda := template_positive_not_lambda typed sorted positive).
 depelim normal; cbn [source_head_tag] in tag; try lia; try discriminate not_lambda.
 - sq. now apply doh_neutral.
 - sq. change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])).
   apply doh_cofix.
 - sq. apply doh_cofix.
Qed.

Lemma template_positive_opaque_agreement {Γ t u A s}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) (positive : declarative_positive_type Σ Γ A)
 (normal_left : C.whnf Σ Γ t) (normal_right : C.whnf Σ Γ u)
 (opaque : declarative_opaque_head Σ Γ t)
 (converted : cumulSpec0 typing Σ Γ Conv t u A) :
 ∥ template_declarative_head_agree Σ Γ t u ∥.
Proof.
 pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ t u A s (sq left) (sq right) (sq sorted) nonproof (sq positive)
   (sq normal_left) (sq normal_right) (sq converted)).
 assert (high : 5 <= source_head_tag t).
 { destruct opaque.
   - rw (neutral_source_head_tag _ _ w). lia.
   - rw cofix_source_head_tag. lia. }
 rw tags in high.
 destruct (template_whnf_high_tag_opaque right sorted positive normal_right high) as [opaque_right].
 sq. apply tdha_neutral.
 exact (comparison_neutral_injectivity hComparison Γ t u A positive opaque opaque_right converted).
Qed.

Lemma template_positive_constructor_type {Γ ind k inst args A s md id cd}
 (declared : declared_constructor Σ (ind,k) md id cd)
 (typed : typing Σ Γ (tConstruct ind k inst args) A) (sorted : typing Σ Γ A (tSort s))
 (normalA : C.whnf Σ Γ A) : ∥ ∑ u params, A = tInd ind u params ∥.
Proof.
 destruct (constructor_at_parameterized_family (wfΣ := wfΣ) declared typed)
   as [instance [count principal]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) principal) as [sp sorted_family].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ principal typed sorted_family).
 destruct (property1_ind_left hInj Γ Conv ind inst _ A sp s sp
   (C.dn_whnf_ind Σ Γ _ _ _) normalA sorted_family sorted types)
   as [u [params [md' [id' [shape rest]]]]]. sq. exists u, params. exact shape.
Qed.

Lemma template_positive_constructor_agreement {Γ ind k inst args u A s md id cd}
 (declared : declared_constructor Σ (ind,k) md id cd)
 (left : typing Σ Γ (tConstruct ind k inst args) A) (right : typing Σ Γ u A)
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (positive : declarative_positive_type Σ Γ A) (normal_right : C.whnf Σ Γ u)
 (converted : cumulSpec0 typing Σ Γ Conv (tConstruct ind k inst args) u A) :
 ∥ template_declarative_head_agree Σ Γ (tConstruct ind k inst args) u ∥.
Proof.
 destruct (positive_type_head (sq wfΣ) (sq positive)) as [[normalA] [not_product not_record]].
 destruct (template_positive_constructor_type declared left sorted normalA) as [[target_inst [params shape]]]. subst A.
 assert (nonrecord : eta_record id = false) by (exact (not_record _ _ _ _ _ eq_refl (proj1 declared))).
 pose proof (tags := positive_head_tags_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ _ u _ s (sq left) (sq right) (sq sorted) nonproof (sq positive)
   (sq (C.dn_whnf_construct Σ Γ _ _ _ _)) (sq normal_right) (sq converted)).
 change (4 = source_head_tag u) in tags. symmetry in tags.
 destruct (source_constructor_tag_shape u tags) as [other_ind [other_k [other_inst [other_args shape]]]]. subst u.
 destruct (typed_constructor_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ _ (sq right))
   as [family [md' [id' [cd' other_declared]]]]. subst other_ind.
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 declared))
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 other_declared))) as [same_md same_id].
 subst md' id'.
 assert (same_index : other_k = k).
 { destruct (Nat.eq_dec other_k k) as [same|different]; [exact same|]. exfalso.
   exact (distinct_constructors_refuted (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
     eq_refl eq_refl declared other_declared nonrecord ltac:(congruence) nonproof
     (sq left) (sq right) (sq sorted) (sq converted)). }
 subst other_k.
 pose proof (left_instance := constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ left).
 pose proof (right_instance := constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ right).
 apply normal_instance_eqb_spec in left_instance. apply normal_instance_eqb_spec in right_instance.
 assert (instances : cmp_universe_instance (compare_universe Σ Conv) inst other_inst).
 { etransitivity; [exact left_instance|now symmetry]. }
 destruct (construct_arguments_conversion_inverse (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   eq_refl eq_refl declared nonrecord nonproof (sq left) (sq right) (sq sorted) (sq converted)) as [arguments].
 sq. apply tdha_constructor; [exact instances|].
 eapply All2_impl; [exact (cumul_ctx_inst_All2 arguments)|]. intros a b [T [compared typed]]. now exists T.
Qed.

Lemma template_nonproduct_type_shape {Γ A s}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (normal : C.whnf Σ Γ A)
 (not_product : match trans A with Ast.tProd _ _ _ => False | _ => True end) :
 ∥ declarative_positive_type Σ Γ A ∥ \/
 ∥ ∑ ind inst params md id cd, (A = tInd ind inst params) *
     (declared_constructor Σ (ind,0) md id cd * (eta_record id = true)) ∥.
Proof.
 destruct (typed_type_head_certificate (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ A s (sq sorted) (sq normal)) as [[n certificate]].
 unfold C.deep_type_whnf in certificate. depelim certificate.
 - left. sq. apply dpt_sort.
 - contradiction not_product.
 - destruct (eta_record idecl) eqn:record.
   + destruct (eta_record_inv record) as [cd [constructors rest]].
     right. sq. exists i, u, args, mdecl, idecl, cd. split; [reflexivity|].
     split; [split; [exact d|now rw constructors]|exact record].
   + left. sq. eapply dpt_ind; [exact d|exact record|].
     apply normal_sort_eqb_spec in e.
     pose proof (same := PCUICNormalComplete.compare_sort_is_prop Conv _ _ e).
     assert (relevant : Sort.is_sprop (subst_instance_sort u idecl.(ind_sort)) = false).
     { change (Sort.is_sprop s = Sort.is_sprop (subst_instance_sort u idecl.(ind_sort))) in same.
       congruence. }
     change (isSortRel (subst_instance_sort u idecl.(ind_sort)) Relevant).
     destruct (subst_instance_sort u idecl.(ind_sort)); try discriminate relevant; reflexivity.
 - left. sq. eapply dpt_neutral; [exact certificate1|exact sorted|].
   destruct s; try discriminate nonproof; reflexivity.
Qed.
End PositiveHeads.
End TemplateConversionPositiveHeadAgreement.

(** * [TemplateConversionWorkerAgreement] *)
From MetaRocq.SafeChecker Require PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
Module TemplateConversionWorkerAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Completeness on returned results for weak-head comparison steps. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.


Import TemplateConversionWorkerPositive TemplateConversionAgreements.TemplateConversionGlobalAgreement.
Section ReadyHeadAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.

Lemma template_compare_ready_products_agree {Γ na nb sa sb sc sd A B C D T U answer}
 (left : typing Σ Γ (tProd na sa sb A B) T)
 (right : typing Σ Γ (tProd nb sc sd C D) U)
 (converted : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd nb sc sd C D) T)
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans (tProd na sa sb A B)) (trans (tProd nb sc sd C D)) = Some answer) : answer = true.
Proof.
 destruct ((proj1 (template_products_conversion_iff wfΣ hInj hNorm left right)) (sq converted))
   as [names [[domains] [codomains]]].
 change ((if eqb na.(binder_relevance) nb.(binder_relevance) then
   template_and (template_compare_types compare (trans_local Γ) (trans A) (trans C))
     (fun _ => template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D))
   else Some false) = Some answer) in computed.
 unfold eq_binder_annot in names. rw names ReflectEq.eqb_refl in computed.
 destruct (template_compare_types compare (trans_local Γ) (trans A) (trans C))
   as [accepted|] eqn:checked_domain; [|discriminate].
 pose proof (yes := complete_types _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ domains).1
   (cumul_typing wfΣ _ Conv _ _ _ domains).2 domains checked_domain). subst accepted.
 change (template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D) = Some answer)
   in computed.
 exact (complete_types _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ codomains).1
   (cumul_typing wfΣ _ Conv _ _ _ codomains).2 codomains computed).
Qed.

Lemma template_compare_ready_sorts_agree {Γ sa sb T U answer}
 (left : typing Σ Γ (tSort sa) T) (right : typing Σ Γ (tSort sb) U)
 (converted : cumulSpec0 typing Σ Γ Conv (tSort sa) (tSort sb) T)
 (computed : (template_constraint_universes Σ).(template_sort_compare) sa sb = Some answer) : answer = true.
Proof.
 pose proof (canonical := type_Sort Σ Γ sa (typing_wf_local left) (conv_boundary_Sort_wf left)).
 pose proof (other := type_Sort Σ Γ sb (typing_wf_local right) (conv_boundary_Sort_wf right)).
 pose proof (at_sort := conv_retarget (wfΣ := wfΣ) converted canonical).
 pose proof (equal := property1_sort hInj Γ Conv sa sb (Sort.super sa) (Sort.super sb) (Sort.super sa)
   (TypingCertificates.dn_whnf_sort Σ Γ sa) (TypingCertificates.dn_whnf_sort Σ Γ sb) canonical other at_sort).
 change (Some (normal_sort_eqb Σ sa sb) = Some answer) in computed.
 assert (accepted : normal_sort_eqb Σ sa sb = true) by (now apply normal_sort_eqb_spec).
 rw accepted in computed. now injection computed.
Qed.
End ReadyHeadAgreement.

Import TemplateConversionAgreements.TemplateConversionHeadAgreement PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction.

Lemma template_compare_ready_inductives universes compare neutral Γ ind ind' inst inst' args other :
 template_compare_ready_heads universes compare neutral Γ
   (trans (tInd ind inst args)) (trans (tInd ind' inst' other)) =
 neutral Γ (trans (tInd ind inst args)) (trans (tInd ind' inst' other)).
Proof. destruct args, other; reflexivity. Qed.

Lemma template_compare_ready_opaque universes compare neutral {cf : checker_flags}
 {Σ : global_env_ext} Γ t u
 (opaque : TypingCertificates.whne Σ Γ t) :
 template_compare_ready_heads universes compare neutral (trans_local Γ) (trans t) (trans u) =
 neutral (trans_local Γ) (trans t) (trans u).
Proof.
 destruct (trans t) eqn:erasedt; destruct (trans u); try reflexivity.
 - apply template_trans_sort_inv in erasedt. subst t. depelim opaque.
   all: try head_absurd.
 - destruct (template_trans_product_inv _ _ _ _ erasedt) as [sa [sb [A [B [[shape erasedA] erasedB]]]]].
   subst t. depelim opaque. all: try head_absurd.
Qed.

Section TypeHeadAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_ready_types_agree {Γ t u sa sb answer}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u (tSort sa))
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (certified_left := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_left _ left).
 pose proof (certified_right := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_right _ right).
 pose proof (agreement := hInj Γ Conv t u sa sb sa certified_left certified_right left right converted).
 depelim agreement.
 - eapply template_compare_ready_sorts_agree; [exact wfΣ|exact hInj|exact left|exact right|exact converted|exact computed].
 - eapply template_compare_ready_products_agree;
     [exact wfΣ|exact hInj|exact hNorm|exact complete_types|exact left|exact right|exact converted|exact computed].
 - rw template_compare_ready_inductives in computed.
   eapply neutral_complete; [exact left|exact right|exact ready_left|exact ready_right| |exact computed].
   apply tdha_ind; [exact c1|exact (cumul_ctx_inst_All2 c2)].
 - rw (template_compare_ready_opaque _ _ _ _ _ _ w) in computed.
   eapply neutral_complete; [exact left|exact right|exact ready_left|exact ready_right| |exact computed].
   apply tdha_neutral. exact (declarative_neutral_injectivity (comparison_neutral_injectivity hComparison)
     Γ A B (tSort sa) (dpt_sort Σ Γ sa) w w0 converted).
Qed.
End TypeHeadAgreement.
End TemplateConversionWorkerAgreement.

(** * [TemplateConversionPositiveAgreement] *)
Module TemplateConversionPositiveAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Completeness on returned results at positive types. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.


Import TemplateConversionWorkerPositive TemplateConversionAgreements.TemplateConversionGlobalAgreement.

Import TemplateConversionWorkerAgreement TemplateConversionAgreements.TemplateConversionHeadAgreement TemplateConversionPositiveHeadAgreement PCUICSafeConversionView PCUICCertifiedNormalComputation.
Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Module C := TypingCertificates.

Lemma template_compare_ready_opaque_head universes compare neutral {cf : checker_flags}
 {Σ : global_env_ext} Γ t u (opaque : declarative_opaque_head Σ Γ t) :
 template_compare_ready_heads universes compare neutral (trans_local Γ) (trans t) (trans u) =
 neutral (trans_local Γ) (trans t) (trans u).
Proof.
 destruct opaque.
 - exact (template_compare_ready_opaque _ _ _ _ _ _ w).
 - rw trans_mkApps. destruct args; reflexivity.
Qed.

Lemma template_compare_ready_constructor universes compare neutral Γ ind k inst args u :
 template_compare_ready_heads universes compare neutral Γ (trans (tConstruct ind k inst args)) u =
 neutral Γ (trans (tConstruct ind k inst args)) u.
Proof. destruct args; reflexivity. Qed.

Section PositiveAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Lemma template_compare_ready_left_type_agrees {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A) (source_type : typing Σ Γ t (tSort s))
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (at_sort := conv_retarget (wfΣ := wfΣ) converted source_type).
 exact (template_compare_ready_types_agree wfΣ hInj hNorm hComparison _ _ complete_types neutral_complete
   source_type (cumul_typing wfΣ _ Conv _ _ _ at_sort).2 normal_left normal_right ready_left ready_right at_sort computed).
Qed.

Theorem template_compare_ready_positive_agrees {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) (positive : declarative_positive_type Σ Γ A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (certified_left := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_left _ left).
 pose proof (certified_right := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_right _ right).
 pose proof (not_lambda := template_positive_not_lambda wfΣ hInj left sorted positive).
 assert (opaque_case : declarative_opaque_head Σ Γ t -> answer = true).
 { intro opaque.
   destruct (template_positive_opaque_agreement wfΣ hInj hNorm hComparison left right sorted nonproof positive
     certified_left certified_right opaque converted) as [agreement].
   rw (template_compare_ready_opaque_head _ _ _ _ _ _ opaque) in computed.
   exact (neutral_complete _ _ _ _ _ _ left right ready_left ready_right agreement computed). }
 depelim certified_left.
 - apply opaque_case. now apply doh_neutral.
 - eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   exact (type_Sort Σ Γ s0 (typing_wf_local left) (conv_boundary_Sort_wf left)).
 - eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   eapply template_source_head_typing; [exact wfΣ|exact left|constructor].
 - discriminate not_lambda.
 - destruct (inversion_tInd left) as [md [id [context [declared rest]]]].
   eapply (template_compare_ready_left_type_agrees left right normal_left normal_right ready_left ready_right converted);
     [|exact computed].
   exact (template_source_head_typing wfΣ left (head_Ind Σ Γ i u0 args md id declared)).
 - destruct (inversion_tConstruct left) as [md [id [cd [context [declared rest]]]]].
   destruct (template_positive_constructor_agreement wfΣ hInj hNorm hComparison declared left right sorted
     nonproof positive certified_right converted) as [agreement].
   rw template_compare_ready_constructor in computed.
   exact (neutral_complete _ _ _ _ _ _ left right ready_left ready_right agreement computed).
 - apply opaque_case. change (declarative_opaque_head Σ Γ (mkApps (tCoFix mfix idx) [])). apply doh_cofix.
 - apply opaque_case. apply doh_cofix.
Qed.
End PositiveAgreement.
End TemplateConversionPositiveAgreement.

(** * [TemplateConversionOpaqueHeads] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionOpaqueHeads.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Opaque variable and constant leaves of evaluated Template heads. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionSimulations.TemplateConversionApplication TemplateConversionSimulations.TemplateConversionReduction TemplateSyntaxEquality.
Import ssreflect ssrbool.
Set Default Goal Selector "!".


Fixpoint template_head_opaque_leaves (declarations : Ast.Env.global_declarations) (Γ : Ast.Env.context) (t : Ast.term) : Prop :=
 match t with
 | Ast.tRel k => option_map TemplateBasicAst.decl_body (nth_error Γ k) = Some None
 | Ast.tConst kn _ => exists cb, template_lookup declarations kn = Some (Ast.Env.ConstantDecl cb) /\ cb.(Ast.Env.cst_body) = None
 | Ast.tApp f _ => template_head_opaque_leaves declarations Γ f
 | Ast.tProj _ c => template_head_opaque_leaves declarations Γ c
 | _ => True
 end.

Lemma template_opaque_leaves_decompose declarations Γ t h args
 (opaque : template_head_opaque_leaves declarations Γ t)
 (decomposed : AstUtils.decompose_app t = (h,args)) :
 template_head_opaque_leaves declarations Γ h.
Proof.
 destruct t; cbn [AstUtils.decompose_app] in decomposed; injection decomposed as <- <-; exact opaque.
Qed.

Lemma template_opaque_leaves_mkApps declarations Γ t args
 (opaque : template_head_opaque_leaves declarations Γ t) :
 template_head_opaque_leaves declarations Γ (Ast.mkApps t args).
Proof. destruct args, t; exact opaque. Qed.

Section OpaqueApplication.
Context (declarations : Ast.Env.global_declarations)
 (reduce : Ast.Env.context -> Ast.term -> option Ast.term).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_opaque_leaves declarations Γ result.

Lemma template_application_step_opaque Γ f args result
 (opaque : template_head_opaque_leaves declarations Γ f)
 (computed : template_application_step reduce Γ f args = Some result) :
 template_head_opaque_leaves declarations Γ result.
Proof.
 destruct f;
   try (match type of opaque with template_head_opaque_leaves _ _ ?f =>
     change (Some (Ast.mkApps f args) = Some result) in computed;
     injection computed as <-; now apply template_opaque_leaves_mkApps end).
 - destruct args as [|a args]; [injection computed as <-; exact I|].
   exact (reductions _ _ _ computed).
 - cbn [template_application_step] in computed.
   destruct (template_unfold false mfix idx) as [[rarg body]|]; [|discriminate].
   destruct (nth_error args rarg) as [arg|].
   2:{ injection computed as <-. apply template_opaque_leaves_mkApps. exact I. }
   destruct (template_fix_relevance mfix idx) as [[]|]; [|injection computed as <-; (apply template_opaque_leaves_mkApps; exact I)|discriminate].
   destruct (reduce Γ arg) as [arg'|]; [|discriminate].
   destruct (AstUtils.decompose_app arg') as [h values].
   destruct h; try (injection computed as <-; apply template_opaque_leaves_mkApps; exact I).
   exact (reductions _ _ _ computed).
Qed.
End OpaqueApplication.

Section Case.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (reduce : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis reductions : forall Γ t result, reduce Γ t = Some result -> template_head_opaque_leaves declarations Γ result.

Lemma template_case_step_opaque Γ ci p c brs result
 (computed : template_case_step declarations universes reduce sort_of compare Γ ci p c brs = Some result) :
 template_head_opaque_leaves declarations Γ result.
Proof.
 unfold template_case_step in computed.
 repeat match type of computed with
 | context [match ?value with _ => _ end] =>
   destruct value eqn:?; cbn beta iota zeta in computed; try discriminate
 end.
 all: first [eapply reductions; exact computed | injection computed as <-; exact I].
Qed.
End Case.

Import TemplateConversionFoundations.TemplateConversionHeadReduction.

Theorem template_whnf_opaque_leaves declarations universes fuel :
 forall Γ t result, template_whnf declarations universes fuel Γ t = Some result ->
 template_head_opaque_leaves declarations Γ result.
Proof.
 induction fuel as [|n ih]; intros Γ t result computed; [discriminate|].
 destruct t; try (injection computed as <-; exact I).
 - change (match nth_error Γ n0 with
     | Some d => match d.(TemplateBasicAst.decl_body) with
       | Some body => template_whnf declarations universes n Γ (Ast.lift (S n0) 0 body)
       | None => Some (Ast.tRel n0) end
     | None => None end = Some result) in computed.
   destruct (nth_error Γ n0) as [d|] eqn:lookup; [|discriminate].
   destruct d.(TemplateBasicAst.decl_body) as [body|] eqn:body_shape.
   + exact (ih _ _ _ computed).
   + injection computed as <-. cbn [template_head_opaque_leaves]. now rw lookup /= body_shape.
 - exact (ih _ _ _ computed).
 - exact (ih _ _ _ computed).
 - rw template_whnf_application_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [h|] eqn:exposed; [|discriminate].
   destruct (AstUtils.decompose_app h) as [f prefix] eqn:decomposed.
   pose proof (opaque := template_opaque_leaves_decompose declarations Γ h f prefix (ih _ _ _ exposed) decomposed).
   exact (template_application_step_opaque declarations _ ih Γ f (prefix ++ args) result opaque computed).
 - change (match template_lookup declarations c with
     | Some (Ast.Env.ConstantDecl cb) => match cb.(Ast.Env.cst_body) with
       | Some body => template_whnf declarations universes n Γ (subst_instance u body)
       | None => Some (Ast.tConst c u) end
     | _ => None end = Some result) in computed.
   destruct (template_lookup declarations c) as [[cb|md]|] eqn:lookup; try discriminate.
   destruct cb.(Ast.Env.cst_body) as [body|] eqn:body_shape.
   + exact (ih _ _ _ computed).
   + injection computed as <-. exists cb. now split.
 - rw template_whnf_case_next in computed.
   exact (template_case_step_opaque _ _ _ _ _ ih _ _ _ _ _ _ computed).
 - rw template_whnf_projection_next in computed.
   destruct (template_whnf declarations universes n Γ t) as [c|] eqn:exposed; [|discriminate].
   pose proof (ready := ih _ _ _ exposed).
   destruct (AstUtils.decompose_app c) as [h args].
   destruct h; try (injection computed as <-; exact ready).
   + destruct (eqb ind proj.(proj_ind)); [|discriminate].
     destruct (nth_error args (proj.(proj_npars) + proj.(proj_arg))); [exact (ih _ _ _ computed)|discriminate].
   + destruct (template_unfold true mfix idx) as [[rarg body]|]; [exact (ih _ _ _ computed)|discriminate].
Qed.

Import config Universes.
Import PCUICAst PCUICTyping PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
Import PCUICDeepNormal.
Import PCUICToTemplate.
Import TemplateConversionFoundations.TemplateConversionEnvironment.

Section OpaqueSourceLeaves.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_opaque_source_rel {Γ k}
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans (tRel k))) :
 PCUICDeepNormal.whne Σ Γ (tRel k).
Proof.
 apply PCUICDeepNormal.dn_whne_rel.
 change (option_map TemplateBasicAst.decl_body (nth_error (map trans_decl Γ) k) = Some None) in opaque.
 rw nth_error_map in opaque.
 destruct (nth_error Γ k) as [[na [body|] A s]|] eqn:selected; try discriminate opaque.
 reflexivity.
Qed.

Lemma template_opaque_source_constant {Γ kn inst A}
 (typed : typing Σ Γ (tConst kn inst) A)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans (tConst kn inst))) :
 ∥ PCUICDeepNormal.whne Σ Γ (tConst kn inst) ∥.
Proof.
 destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
 destruct opaque as [raw [lookup body]].
 rw (template_declared_constant wfΣ translated _ _ declared) in lookup.
 injection lookup as <-.
 change (option_map trans cb.(cst_body) = None) in body.
 assert (source_body : cb.(cst_body) = None).
 { destruct cb.(cst_body) as [value|] eqn:source; [discriminate body|reflexivity]. }
 sq. eapply PCUICDeepNormal.dn_whne_const; eassumption.
Qed.


Definition template_simple_source_head (t : term) : bool :=
 match t with
 | tRel _ | tSort _ | tProd _ _ _ _ _ | tLambda _ _ _ _ _ _ | tConst _ _
 | tInd _ _ _ | tConstruct _ _ _ _ | tFix _ _ | tCoFix _ _ => true
 | _ => false
 end.

Theorem template_simple_source_whnf {Γ t A}
 (typed : typing Σ Γ t A) (simple : template_simple_source_head t = true)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans t)) :
 ∥ PCUICDeepNormal.whnf Σ Γ t ∥.
Proof.
 destruct t; try discriminate simple;
   try solve [sq; first [apply PCUICDeepNormal.dn_whnf_sort | apply PCUICDeepNormal.dn_whnf_prod |
     apply PCUICDeepNormal.dn_whnf_lambda | apply PCUICDeepNormal.dn_whnf_ind |
     apply PCUICDeepNormal.dn_whnf_construct | apply PCUICDeepNormal.dn_whnf_cofix]].
 - sq. apply PCUICDeepNormal.dn_whnf_ne. exact (template_opaque_source_rel opaque).
 - destruct (template_opaque_source_constant typed opaque) as [neutral].
   sq. now apply PCUICDeepNormal.dn_whnf_ne.
 - sq. apply PCUICDeepNormal.dn_whnf_ne.
   destruct (unfold_fix mfix idx) as [[rarg body]|] eqn:unfolded.
   + change (PCUICDeepNormal.whne Σ Γ (mkApps (tFix mfix idx) [])).
     eapply PCUICDeepNormal.dn_whne_fix_short; [exact unfolded|]. destruct rarg; reflexivity.
   + now apply PCUICDeepNormal.dn_whne_fix_undef.
Qed.
End OpaqueSourceLeaves.
End TemplateConversionOpaqueHeads.

(** * [TemplateConversionWhnfSimulation] *)
Module TemplateConversionWhnfSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Kernel weak-head certificates for successful Template evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICDeepNormal.
Import TemplateConversionOpaqueHeads.

Definition template_whnf_origin {cf : checker_flags} (Σ : global_env_ext) Γ t A raw : Type :=
 ∑ u, (trans u = raw) * (cumulSpec0 typing Σ Γ Conv t u A * PCUICDeepNormal.whnf Σ Γ u).

Section WhnfHeadSteps.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Lemma template_whnf_origin_self {Γ t A raw}
 (typed : typing Σ Γ t A) (normal : PCUICDeepNormal.whnf Σ Γ t) (erased : trans t = raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof. sq. exists t. exact (erased, (cumul_Refl typing Σ Γ Conv t A typed, normal)). Qed.

Lemma template_whnf_origin_simple_self {Γ t A raw}
 (typed : typing Σ Γ t A) (simple : template_simple_source_head t = true)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans t)) (erased : trans t = raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct (template_simple_source_whnf wfΣ translated typed simple opaque) as [normal].
 exact (template_whnf_origin_self typed normal erased).
Qed.

Lemma template_whnf_origin_continue {Γ t u A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (read : template_whnf declarations universes n (trans_local Γ) (trans u) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct (heads _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ converted).2 sorted nonproof read)
   as [[v [erased [next normal]]]].
 sq. exists v. split; [exact erased|]. split; [|exact normal].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact converted|exact next].
Qed.

Theorem template_whnf_origin_simple_step {Γ t A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (simple : match t with tApp _ _ _ _ _ _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ => False | _ => True end)
 (read : template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|sort|na sa sb X Y|na sa sb X Y b|
   na sa a X b Y|na sa sb X Y f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars sort c|ds k|ds k|prim]; try contradiction.
 - destruct (template_typed_rel_lookup typed) as [d selected].
   destruct d.(decl_body) as [body|] eqn:defined.
   + rw (template_whnf_trans_local_definition declarations universes n Γ i d body selected defined) in read.
     eapply template_whnf_origin_continue; [exact typed|exact sorted|exact nonproof| |exact read].
     eapply ComputationalSoundness.rel_step_comparison_sound; [exact wfΣ| |exact typed].
     now rw selected /= defined.
   + rw (template_whnf_trans_assumption declarations universes n Γ i d selected defined) in read.
     injection read as <-. eapply template_whnf_origin_self; [exact typed| |reflexivity].
     apply PCUICDeepNormal.dn_whnf_ne. apply PCUICDeepNormal.dn_whne_rel. now rw selected /= defined.
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - rw template_whnf_trans_let in read.
   eapply template_whnf_origin_continue; [exact typed|exact sorted|exact nonproof| |exact read].
   exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
 - destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
   destruct cb.(cst_body) as [body|] eqn:defined.
   + rw (template_whnf_trans_constant wfΣ translated universes n Γ kn inst cb body declared defined) in read.
     eapply template_whnf_origin_continue; [exact typed|exact sorted|exact nonproof| |exact read].
     exact (ComputationalSoundness.constant_step_comparison_sound wfΣ declared defined typed).
   + rw (template_whnf_trans_axiom wfΣ translated universes n Γ kn inst cb declared defined) in read.
     injection read as <-. eapply template_whnf_origin_self; [exact typed| |reflexivity].
     apply PCUICDeepNormal.dn_whnf_ne. eapply PCUICDeepNormal.dn_whne_const; eassumption.
 - destruct n; destruct args; try discriminate read;
     injection read as <-; (eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity]).
 - destruct n; destruct args; try discriminate read;
     injection read as <-; (eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity]).
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
Qed.
End WhnfHeadSteps.
End TemplateConversionWhnfSimulation.

(** * [TemplateConversionTermAgreement] *)
Module TemplateConversionTermAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Completeness on returned results for term comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.

Import TemplateConversionWorkerPositive TemplateConversionAgreements.TemplateConversionRecordTelescope.


Import TemplateConversionTermPositive TemplateConversionAgreements.TemplateConversionHeadAgreement TemplateConversionPositiveAgreement TemplateConversionPositiveHeadAgreement TemplateConversionWhnfSimulation PCUICCertifiedNormalComputation PCUICSafeConversionView.
Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Module C := TypingCertificates.
Section TermAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_observations_agree {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (normalA : C.whnf Σ Γ A)
 (not_product : match trans A with Ast.tProd _ _ _ => False | _ => True end)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_observations declarations (template_constraint_universes Σ)
   compare neutral (trans_local Γ) (trans A) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (template_nonproduct_type_shape wfΣ hInj hNorm hComparison sorted nonproof normalA not_product)
   as [[positive]|[[ind [inst [params [md [id [cd [shape [declared record]]]]]]]]]].
 - unfold template_compare_observations in computed.
   destruct (AstUtils.decompose_app (trans A)) as [h args] eqn:decomposed.
   destruct h; try discriminate computed;
     try solve [exact (template_compare_ready_positive_agrees wfΣ hInj hNorm hComparison _ _
       complete_types neutral_complete left right sorted nonproof positive normal_left normal_right
       ready_left ready_right converted computed)].
   destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [source_args [shape erased]]. subst A.
   destruct (inversion_tInd sorted) as [md [id [context [declared rest]]]] .
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   pose proof (positive_head := positive_type_head (sq wfΣ) (sq positive)).
   pose proof (nonrecord := (proj2 (proj2 positive_head)) _ _ _ _ _ eq_refl declared).
   rw lookup (template_translated_eta_record _ _ _ _ _ _ body) nonrecord in computed.
   exact (template_compare_ready_positive_agrees wfΣ hInj hNorm hComparison _ _ complete_types neutral_complete
     left right sorted nonproof positive normal_left normal_right ready_left ready_right converted computed).
 - subst A.
   destruct (template_declared_inductive wfΣ translated (proj1 declared))
     as [rawmd [rawid [[block body] lookup]]].
   unfold template_compare_observations in computed.
   change (trans (tInd ind inst params)) with (Ast.mkApps (Ast.tInd ind inst) (map trans params)) in computed.
   rw (AstUtils.decompose_app_mkApps (Ast.tInd ind inst) _ eq_refl) lookup
     (template_translated_eta_record _ _ _ _ _ _ body) record
     (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 declared) in computed.
   exact (template_record_walk_complete wfΣ compare declared record left right block body answer
     complete converted computed).
Qed.

Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Hypothesis head_ready : forall Γ t raw, head Γ t = Some raw -> template_head_ready raw.

Theorem template_compare_step_nonproduct_agrees {Γ A H s t u answer}
 (sortedA : typing Σ Γ A (tSort s)) (sortedH : typing Σ Γ H (tSort s))
 (nonproof : Sort.is_sprop s = false) (normalH : C.whnf Σ Γ H)
 (type_conversion : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (not_product : match trans H with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head (trans_local Γ) (trans A) = Some (trans H))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (head (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans H); try contradiction; rw readt in computed; discriminate. }
 destruct (head (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans H); try contradiction; rw readt readu in computed; discriminate. }
 rw (template_compare_step_observations _ _ _ _ _ _ _ _ _ _ _ _ _
   not_product type_head readt readu) in computed.
 destruct (strong_heads _ _ _ _ _ left sortedA nonproof readt) as [[t' [erasedt [convertedt normalt]]]].
 destruct (strong_heads _ _ _ _ _ right sortedA nonproof readu) as [[u' [erasedu [convertedu normalu]]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 assert (left_at_H : typing Σ Γ t' H) by (eapply type_Cumul; eassumption).
 assert (right_at_H : typing Σ Γ u' H) by (eapply type_Cumul; eassumption).
 assert (between : cumulSpec0 typing Σ Γ Conv t' u' A).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|now apply cumul_Sym|].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact converted|exact convertedu]. }
 pose proof (readyt := head_ready _ _ _ readt). rw -erasedt in readyt.
 pose proof (readyu := head_ready _ _ _ readu). rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 exact (template_compare_observations_agree sortedH nonproof normalH not_product left_at_H right_at_H
   normalt normalu readyt readyu (conv_retarget (wfΣ := wfΣ) between left_at_H) computed).
Qed.

Theorem template_compare_step_eta_agrees {Γ A t u na sa sb D E sp parent_sort answer}
 (left : typing Σ Γ t A)
 (product : typing Σ Γ (tProd na sa sb D E) (tSort sp))
 (left_at_product : typing Σ Γ t (tProd na sa sb D E))
 (right_at_product : typing Σ Γ u (tProd na sa sb D E))
 (type_head : head (trans_local Γ) (trans A) = Some (trans (tProd na sa sb D E)))
 (relevance : Sort.is_sprop parent_sort = Sort.is_sprop sp)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head compare neutral
   (trans_local Γ) (trans A) parent_sort (trans t) (trans u) = Some answer) : answer = true.
Proof.
 unfold template_compare_step in computed. rw type_head in computed.
 change (compare (trans_local (Γ ,, vass na sa D)) (trans E) parent_sort
     (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
     (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]) = Some answer) in computed.
 pose proof (codomain := inversion_Prod_codom product).
 destruct (eta_fun_conversion_inverse (sq wfΣ) (sq product) (sq left_at_product) (sq right_at_product)
   (sq (conv_retarget (wfΣ := wfΣ) converted left_at_product))) as [body_conversion].
 rw -(template_trans_eta na sa sb D E t) -(template_trans_eta na sa sb D E u) in computed.
 exact (complete _ _ _ _ _ _ _ codomain (eq_trans relevance (template_product_relevance wfΣ hInj product))
   (cumul_typing wfΣ _ Conv _ _ _ body_conversion).1
   (cumul_typing wfΣ _ Conv _ _ _ body_conversion).2 body_conversion computed).
Qed.

Theorem template_compare_step_terms_agree {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (head (trans_local Γ) (trans A)) as [rawH|] eqn:readA.
 2:{ unfold template_compare_step in computed. rw readA in computed. discriminate. }
 assert (sort_sort : typing Σ Γ (tSort s) (tSort (Sort.super s)))
   by (eapply type_Sort; [exact (typing_wf_local sorted)|exact (typing_wf_sort wfΣ sorted)]).
 assert (super_relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
 destruct (strong_heads _ _ _ _ _ sorted sort_sort super_relevant readA)
   as [[H [erasedH [convertedA normalH]]]].
 pose proof (typedH := (cumul_typing wfΣ _ Conv _ _ _ convertedA).2).
 pose proof (certifiedH := ComputationalCertification.computational_derivation_certification wfΣ hInj normalH _ typedH).
 rw -erasedH in readA.
 destruct (trans H) eqn:shape;
   try solve [eapply (template_compare_step_nonproduct_agrees sorted typedH nonproof certifiedH convertedA left right);
     [rw shape; exact I|now rw shape|exact converted|exact computed]].
 destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [D [E [[source erasedD] erasedE]]]]]. subst H.
 assert (left_at_product : typing Σ Γ t (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 assert (right_at_product : typing Σ Γ u (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 eapply (template_compare_step_eta_agrees left typedH left_at_product right_at_product);
   [now rw shape|reflexivity|exact converted|exact computed].
Qed.
End TermAgreement.
End TemplateConversionTermAgreement.

(** * [TemplateConversionWhnfCaseShape] *)
From MetaRocq.SafeChecker Require PCUICCertifiedTypeComputation.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonEquivalence.
Module TemplateConversionWhnfCaseShape.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Irrelevant case shape from logical head normalization. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICDeepNormal.
Import TemplateConversionOpaqueHeads.

Import TemplateConversionAgreements.TemplateConversionSingleton PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Import PCUICSafeConversionView PCUICCertifiedHeadComputation.

Section IrrelevantCaseShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ).

Theorem template_relevant_irrelevant_case_shape {Γ ci p c brs T source_sort md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (irrelevant : id.(ind_relevance) = Irrelevant) :
 (id.(ind_ctors) = [] /\ brs = []) \/ ∥ D.irrelevant_case_data Σ Γ ci p c brs ∥.
Proof.
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
   + right. sq. exact (computational_case_data wfΣ _ _ _ _ _ d).
   + left. split; [|exact e1].
     destruct (declared_inductive_inj
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
       (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [same_md same_id].
     now rw -same_id.
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   all: try solve [exfalso; match goal with
     found : declared_inductive Σ ?ind ?md' ?id', relevant : ?id'.(ind_relevance) = Relevant |- _ =>
     exact (PCUICNormalComplete.relevance_absurd wfΣ found declared relevant irrelevant) end].
   all: try solve [right; sq; match goal with data : C.irrelevant_case_data _ _ _ _ _ _ |- _ =>
     exact (computational_case_data wfΣ _ _ _ _ _ data) end].
   all: exfalso; exact (PCUICNormalComplete.relevance_absurd wfΣ d declared e irrelevant).
Qed.
End IrrelevantCaseShape.

Import PCUICConversionCongruence.
Section RelevantCaseShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Theorem template_relevant_case_scrutinee_shape {Γ ci p c brs T source_sort md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (normal_c : D.whnf Σ Γ c) :
 ∥ D.whne Σ Γ c ∥ \/ ∥ ∑ k inst args, c = tConstruct ci.(ci_ind) k inst args ∥.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq typed)) as [[returned [scrutinee [side branches]]]].
 pose proof (certified_c := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_c _ scrutinee).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   + left. sq. exact (certified_whne_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ normal scrutinee).
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d.(C.ic_declared) relevant d.(C.ic_relevance)).
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d relevant e).
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   + right. sq. exists k, u0, args. reflexivity.
   + exfalso. exact (PCUICNormalComplete.relevance_absurd wfΣ declared d.(C.ic_declared) relevant d.(C.ic_relevance)).
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_c reduction1).
Qed.
End RelevantCaseShape.
End TemplateConversionWhnfCaseShape.

(** * [TemplateConversionWhnfApplication] *)
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
Module TemplateConversionWhnfApplication.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certificates for Template application evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.


Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.



Import PCUICSafeConversionView PCUICCertifiedHeadComputation PCUICCertifiedTypeComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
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

Import TemplateConversionSimulations.TemplateConversionApplication TemplateConversionWhnfSimulation PCUICFixArgumentRelevance.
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
End TemplateConversionWhnfApplication.

(** * [TemplateConversionWhnfRelevantCase] *)
Module TemplateConversionWhnfRelevantCase.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certificates for relevant Template case evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.


Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.

Section RelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_relevant_case_whnf_origin_step {Γ ci p c brs T source_sort raw md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) : ∥ template_whnf_origin Σ Γ (tCase ci p c brs) T raw ∥.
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
 assert (sortedI : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
   (tSort id.(ind_sort)@[p.(puinst)])).
 { eapply type_Ind; [exact (typing_wf_local scrutinee)|exact declared| |]; destruct side; assumption. }
 assert (relevantI : Sort.is_sprop id.(ind_sort)@[p.(puinst)] = false).
 { pose proof (compat := ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) declared).2).
   rw relevant in compat. destruct id.(ind_sort); cbn in compat |- *; try contradiction; try discriminate; reflexivity. }
 destruct (strong_heads _ _ _ _ _ scrutinee sortedI relevantI read_c) as [[c' [erased [converted normal_c']]]].
 pose proof (scrutinee' := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (congruence := ComputationalSoundness.case_scrutinee_comparison_sound wfΣ typed
   (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
 pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ congruence).2).
 destruct (template_relevant_case_scrutinee_shape wfΣ hNorm hInj hComparison
   typed' sorted nonproof declared relevant normal_c') as [[neutral]|[[idx [u [values source]]]]].
 - assert (not_value : PCUICDeepNormalDeterminism.value_former c' = false).
   { eapply PCUICDeepNormalDeterminism.whne_not_value_former; exact neutral. }
   destruct (AstUtils.decompose_app rawc) as [h args] eqn:decomposed.
   destruct h; try discriminate read; try (injection read as <-; sq; exists (tCase ci p c' brs); split;
     [cbn [trans]; now rw erased|split; [exact congruence|apply D.dn_whnf_ne; eapply D.dn_whne_case; eassumption]]).
   assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tConstruct ind idx u, args)) by (now rw erased).
   destruct (template_trans_constructor_inv wfΣ hInj scrutinee' source_head) as [fields [shape fields_erased]].
   subst c'. discriminate not_value.
 - subst c'. rw -erased in read.
   change (trans (tConstruct ci.(ci_ind) idx u values)) with (Ast.mkApps (Ast.tConstruct ci.(ci_ind) idx u) (map trans values)) in read.
   rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl) ReflectEq.eqb_refl in read.
 destruct (universes.(template_instance_compare) u p.(puinst)) as [same|] eqn:instances; [|discriminate].
 destruct same; [|discriminate].
 rw nth_error_map in read.
 destruct (nth_error brs idx) as [br|] eqn:branch; [|discriminate].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map in read.
 destruct (nth_error id.(ind_ctors) idx) as [cd|] eqn:constructor; [|discriminate].
 destruct branches as [size branches].
 pose proof (branch_shape := (All2i_nth_error branches constructor branch).1).
 assert (npars : md.(ind_npars) = ci.(ci_npar)) by (destruct side; assumption).
 pose proof (arity := template_constructor_case_arity wfΣ (conj declared constructor) npars branch_shape scrutinee').
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)) by (destruct side; assumption).
 rw (template_case_step_iota wfΣ translated universes head sort_of compare
   declared relevant constructor branch branch_shape consistent parameters arity instances
   ltac:(rw erased; exact read_c)) in read_original.
 pose proof (step := template_iota_reduction_sound wfΣ hInj declared relevant branch arity typed').
 assert (to_branch : cumulSpec0 typing Σ Γ Conv (tCase ci p c brs)
     (iota_red ci.(ci_npar) p values br) T).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
 exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof to_branch read_original).
Qed.
End RelevantCase.
End TemplateConversionWhnfRelevantCase.

(** * [TemplateConversionErasedHeadOrder] *)
Module TemplateConversionErasedHeadOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Lifting certified head accessibility to erased states. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import PCUICSafeConversionView.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ErasedHeads.
Context {cf : checker_flags} (Σ : global_env_ext) (Γ : context) (A : term).

(** The witness is logical. The represented state contains only Template syntax. *)
Record template_typed_head : Type := {
 template_head_term : Ast.term;
 template_head_source : ∥ ∑ t, typing Σ Γ t A * (trans t = template_head_term) ∥
}.

(** A raw step must work for every well-typed annotation of its source.
    This permits the source annotation to change between successive steps. *)
Definition template_erased_head_step (next current : template_typed_head) : Prop :=
 forall t, typing Σ Γ t A -> trans t = current.(template_head_term) ->
 ∥ ∑ u, TypingCertificates.whred1 Σ Γ t u * typing Σ Γ u A *
   (trans u = next.(template_head_term)) ∥.

Lemma template_erased_head_accessible t
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 forall current, typing Σ Γ t A -> trans t = current.(template_head_term) ->
 Acc template_erased_head_step current.
Proof.
 induction accessible as [t earlier ih]. intros current typed erased.
 constructor. intros next step.
 destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
 exact (ih u (inhabits reduction) next typed_u erased_u).
Qed.

Theorem template_erased_head_well_founded (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false) :
 well_founded template_erased_head_step.
Proof.
 intros current. destruct current.(template_head_source) as [[t [typed erased]]].
 exact (template_erased_head_accessible t
   (certified_normal_weak_head_accessible wfΣ hNorm hInj typed sorted nonproof)
   current typed erased).
Qed.

Corollary template_erased_head_no_fixed_point (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false) current :
 ~ template_erased_head_step current current.
Proof.
 pose proof (accessible := template_erased_head_well_founded wfΣ hNorm hInj s sorted nonproof current).
 intro step. induction accessible as [current earlier ih]. exact (ih current step step).
Qed.


Corollary template_erased_head_no_return (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 s (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 next current (same : next.(template_head_term) = current.(template_head_term)) :
 ~ template_erased_head_step next current.
Proof.
 intro step. apply (template_erased_head_no_fixed_point wfΣ hNorm hInj s sorted nonproof current).
 intros t typed erased. destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
 sq. exists u. split; [exact (reduction, typed_u)|]. now rw -same.
Qed.


(** Recursive inspection can require the head of a proof subterm. Its parent
    certificate supplies accessibility even though proof erasure alone does not. *)
Record template_supported_head : Type := {
 template_supported_term : Ast.term;
 template_supported_source : ∥ ∑ t, typing Σ Γ t A * (trans t = template_supported_term) *
   Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t ∥
}.

Definition template_supported_head_step (next current : template_supported_head) : Prop :=
 forall t, typing Σ Γ t A -> trans t = current.(template_supported_term) ->
 ∥ ∑ u, TypingCertificates.whred1 Σ Γ t u * typing Σ Γ u A *
   (trans u = next.(template_supported_term)) ∥.

Lemma template_supported_head_accessible t
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 forall current, typing Σ Γ t A -> trans t = current.(template_supported_term) ->
 Acc template_supported_head_step current.
Proof.
 induction accessible as [t earlier ih]. intros current typed erased.
 constructor. intros next step.
 destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
 exact (ih u (inhabits reduction) next typed_u erased_u).
Qed.

Theorem template_supported_head_well_founded : well_founded template_supported_head_step.
Proof.
 intros current. destruct current.(template_supported_source) as [[t [[typed erased] accessible]]].
 exact (template_supported_head_accessible t accessible current typed erased).
Qed.

Definition template_supported_head_of_accessible t (typed : typing Σ Γ t A)
 (accessible : Acc (fun x y => inhabited (TypingCertificates.whred1 Σ Γ y x)) t) :
 template_supported_head :=
 {| template_supported_term := trans t; template_supported_source := sq (t; ((typed, eq_refl), accessible)) |}.

Definition template_supported_head_of_certificate (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 t u (typed : typing Σ Γ t A) (reduction : TypingCertificates.whred Σ Γ t u)
 (normal : TypingCertificates.whnf Σ Γ u) : template_supported_head :=
 template_supported_head_of_accessible t typed
   (certified_derivation_weak_head_accessible wfΣ hNorm hInj _ reduction normal).

Lemma template_supported_head_no_fixed_point current : ~ template_supported_head_step current current.
Proof.
 pose proof (accessible := template_supported_head_well_founded current).
 intro loop. induction accessible as [current earlier ih]. exact (ih current loop loop).
Qed.

Corollary template_supported_head_no_return next current
 (same : next.(template_supported_term) = current.(template_supported_term)) :
 ~ template_supported_head_step next current.
Proof.
 assert (self : template_supported_head_step next current -> template_supported_head_step current current).
 { intros step t typed erased. destruct (step t typed erased) as [[u [[reduction typed_u] erased_u]]].
   sq. exists u. split; [exact (reduction, typed_u)|]. now rw -same. }
 intro step. exact (template_supported_head_no_fixed_point current (self step)).
Qed.
End ErasedHeads.
End TemplateConversionErasedHeadOrder.

(** * [TemplateConversionWhnfCaseGuard] *)
Module TemplateConversionWhnfCaseGuard.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Kernel neutrality certificates for rejected singleton guards. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICDeepNormal.
Import TemplateConversionOpaqueHeads.

Import TemplateConversionAgreements.TemplateConversionSingleton PCUICCertifiedNormalComputation PCUICCertifiedTypeComputation.
Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction PCUICNormalComparisonEquivalence.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section SingletonRejection.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_singleton_data_fields_whne {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left := C.ic_left_typing certified).
 pose proof (right := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left)).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ left sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ right sorted) as [mS [nr normal_right]].
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right).
 - unfold normal_case_guard. now rw fields.
Qed.

Theorem template_singleton_rejected_whne {Γ ci p c brs T L B}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B false) :
 ∥ D.whne Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (guard := template_singleton_guard_correct wfΣ d typed left right compared).
 assert (different : ∥ cumulSpec0 typing Σ (D.ic_context d) Conv
   (D.ic_left d) (D.ic_right d) (tSort p.(psort)) ∥ -> False).
 { intro converted. discriminate ((proj2 guard) converted). }
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left_typed := C.ic_left_typing certified).
 pose proof (right_typed := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left_typed) (typing_wf_sort wfΣ left_typed)).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ left_typed sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ right_typed sorted) as [mS [nr normal_right]].
 assert (unequal : normal_form_eqb Σ nl nr = false).
 { destruct (normal_form_eqb Σ nl nr) eqn:equal; [|reflexivity].
   exfalso. apply different. sq. eapply deep_normal_comparison_sound; eassumption. }
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 sq. eapply D.dn_whne_case_irrel with (d := d) (nl := nl) (nr := nr); [| |unfold normal_case_guard; now rw unequal Bool.andb_false_r].
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left) left_typed).
 - exact (bridge _ _ _ _ _ (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right) right_typed).
Qed.

Lemma template_rejected_type_comparison_verdict
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ L B source_sort read_sort}
 (left : typing Σ Γ L (tSort source_sort))
 (read_left : typing Σ Γ L (tSort read_sort))
 (computed : compare (trans_local Γ) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 template_verdict Σ Γ (tSort source_sort) L B false.
Proof.
 split; [discriminate|]. intros [converted].
 pose proof (at_read_sort := conv_retarget (wfΣ := wfΣ) converted read_left).
 pose proof (sorted := type_Sort Σ _ read_sort (typing_wf_local read_left) (typing_wf_sort wfΣ read_left)).
 exact (complete _ _ _ _ _ _ sorted read_left
   (cumul_typing wfΣ _ Conv _ _ _ at_read_sort).2 at_read_sort computed).
Qed.


Theorem template_singleton_runtime_rejection_whnf
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (complete : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true)
 {Γ ci p c brs T L B read_sort}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (read_left : typing Σ (D.ic_context d) L (tSort read_sort))
 (computed : compare (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
   (trans L) (trans B) = Some false) :
 ∥ D.whnf Σ Γ (tCase ci p c brs) ∥.
Proof.
 pose proof (verdict := template_rejected_type_comparison_verdict compare complete
   (cumul_typing wfΣ _ Conv _ _ _ left).2 read_left computed).
 destruct (template_singleton_rejected_whne d typed left right verdict) as [neutral].
 sq. now apply D.dn_whnf_ne.
Qed.


Theorem template_singleton_accepted_certified_step {Γ ci p c brs T L B}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
 (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
 (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
 ∥ C.whred1 Σ Γ (tCase ci p c brs) (D.ic_reduct d) ∥.
Proof.
 pose proof (verdict := template_singleton_guard_correct wfΣ d typed left right compared).
 destruct ((proj1 verdict) eq_refl) as [guard].
 pose proof (parts := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose (certified := ComputationalCertification.certified_case_data d parts).
 pose proof (left_typed := C.ic_left_typing certified).
 pose proof (right_typed := C.ic_right_typing certified).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left_typed) (typing_wf_sort wfΣ left_typed)).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ left_typed sorted) as [nS [nl normal_left]].
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ right_typed sorted) as [mS [nr normal_right]].
 pose proof (equal := (certified_normal_comparison_iff_from_injectivity wfΣ hNorm hInj hComparison
   normal_left normal_right).2 guard).
 sq. change (C.whred1 Σ Γ (tCase ci p c brs) (C.ic_reduct certified)).
 eapply C.dn_iota_irrel with (d := certified) (nl := nl) (nr := nr).
 - exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_left).
 - exact (PCUICNormalComplete.deep_normal_sort_type wfΣ normal_right).
 - apply normal_case_guard_intro; [exact fields|exact equal].
Qed.
End SingletonRejection.
End TemplateConversionWhnfCaseGuard.

(** * [TemplateConversionSingletonPreparation] *)
Module TemplateConversionSingletonPreparation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Certified source progress for singleton preparation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.


Import TemplateConversionWhnfCaseGuard TemplateConversionAgreements.TemplateConversionCaseSimulation TemplateConversionErasedHeadOrder PCUICConversionCongruence.
Import PCUICNormalComparisonInduction.
Module C := TypingCertificates.
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition template_singleton_prepare declarations
 (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ ci (p : Ast.predicate Ast.term) c brs : option Ast.term :=
 let* (md,id) := template_inductive declarations ci.(ci_ind) in
 match id.(Ast.Env.ind_relevance),id.(Ast.Env.ind_ctors),brs,id.(Ast.Env.ind_kelim) with
 | Irrelevant,[cd],[br],IntoAny =>
   let* indices := p.(Ast.pinvert) in
   let* result := template_motive_application ci md id p indices c in
   let* (fields,branchType) := template_branch_application ci md id p cd 0 br.(Ast.bcontext) in
   let branchΓ := fields ++ Γ in
   let result := Ast.lift #|fields| 0 result in
   let* guard := template_compare_types compare branchΓ result branchType in
   if template_constructor_fields_are_proofs cd && guard then
     let projections := template_make_projections ci p c
       (map TemplateBasicAst.decl_name cd.(Ast.Env.cstr_args)) #|fields| fields in
     let* values := template_context_values fields (List.rev projections) in
     Some (Ast.subst0 values br.(Ast.bbody))
   else None
 | _,_,_,_ => None
 end.

Lemma template_singleton_prepared_evaluation declarations universes head sort_of compare
 Γ ci p c brs reduct
 (prepared : template_singleton_prepare declarations head sort_of compare Γ ci p c brs = Some reduct) :
 template_case_step declarations universes head sort_of compare Γ ci p c brs =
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
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_singleton_preparation_progress {Γ ci p c brs T raw}
 (d : PCUICDeepNormal.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (read : template_singleton_prepare declarations head sort_of compare (trans_local Γ)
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
 try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in read.
 destruct (template_singleton_motive wfΣ d typed block body) as [R [motive left]].
 rw motive in read.
 destruct (template_singleton_branch_type wfΣ d typed block body) as [B [branch right]].
 cbn [template_erased_branch] in read.
 rw branch in read.
 rw -(template_singleton_context_trans d) trans_local_length -trans_lift in read.
 fold trans in read.
 set (Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1) in *.
 rw (template_compare_types_at_sort declarations universes n _ p.(psort)) in read.
 destruct (compare (trans_local (D.ic_context d)) (Ast.tSort p.(psort)) (Sort.super p.(psort))
     (trans (lift0 #|Δ| R)) (trans B)) as [accepted|] eqn:compared; [|discriminate].
 rw template_constructor_proof_fields in read.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl)) eqn:fields;
   cbn in read; [|destruct accepted; discriminate].
 destruct accepted; [|discriminate].
 pose proof (Ltyped := (cumul_typing wfΣ _ Conv _ _ _ left).2).
 pose proof (Btyped := (cumul_typing wfΣ _ Conv _ _ _ right).2).
 pose proof (assigned := type_Sort Σ (D.ic_context d) p.(psort)
   (typing_wf_local Ltyped) (typing_wf_sort wfΣ Ltyped)).
 destruct (comparisons _ _ _ _ _ assigned Ltyped Btyped compared) as [guard].
 pose proof (guard_old := conv_retarget (wfΣ := wfΣ) guard Ltyped).
 assert (verdict : template_verdict Σ (D.ic_context d) (tSort p.(psort)) (lift0 #|Δ| R) B true).
 { split; [intros _; exact (sq guard_old)|intros _; reflexivity]. }
 destruct (template_singleton_accepted_sound wfΣ d fields typed left right verdict) as [step].
 destruct (template_singleton_reduct_trans d) as [substitution [computed reduct]].
 rw trans_local_length in computed.
 rw computed /= reduct in read.
 injection read as <-.
 destruct (template_singleton_accepted_certified_step wfΣ hNorm hInj hComparison d fields typed left right verdict)
   as [certified_step].
 sq. exists (D.ic_reduct d). exact ((certified_step, (cumul_typing wfΣ _ Conv _ _ _ step).2), eq_refl).
Qed.



Theorem template_singleton_preparation_lifts_erasure {Γ ci p c brs T raw}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (prepared : template_singleton_prepare declarations head sort_of compare (trans_local Γ)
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
 assert (prepared' : template_singleton_prepare declarations head sort_of compare (trans_local Γ)
   ci (template_erased_predicate p') (trans c') (map template_erased_branch [br']) = Some raw).
 { now rw erasedp erasedc erasedbrs. }
 exact (template_singleton_preparation_progress d' typed_t prepared').
Qed.


Theorem template_singleton_preparation_no_fixed_point {Γ ci p c brs T s raw}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort s)) (nonproof : Sort.is_sprop s = false)
 (prepared : template_singleton_prepare declarations head sort_of compare (trans_local Γ)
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
End TemplateConversionSingletonPreparation.

(** * [TemplateConversionWhnfSingleton] *)
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalComparison.
Module TemplateConversionWhnfSingleton.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certification of singleton case evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.


Import TemplateConversionWhnfCaseGuard TemplateConversionAgreements.TemplateConversionCaseSimulation TemplateConversionErasedHeadOrder PCUICConversionCongruence.
Import PCUICNormalComparisonInduction.
Module C := TypingCertificates.
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Import TemplateConversionSingletonPreparation TemplateConversionWhnfSimulation PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
Import PCUICComputationalNormalComparison.

Lemma template_certified_step_conversion {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) {Γ t u T}
 (step : C.whred1 Σ Γ t u) (typed : typing Σ Γ t T) : cumulSpec0 typing Σ Γ Conv t u T.
Proof.
 pose (bridge := certified_type_computation wfΣ hNorm hInj hComparison).
 pose (computed := certified_head_derivation_computation wfΣ hNorm hInj bridge _ step T typed).
 pose (red := D.dn_red_step Σ Γ t u u computed (D.dn_red_refl Σ Γ u)).
 exact (ComputationalComparison.comp_whred_comparison_sound wfΣ hInj red typed).2.
Qed.

Section SingletonHead.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_singleton_whnf_origin_step {Γ ci p c brs T source_sort raw}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) : ∥ template_whnf_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (template_singleton_prepare declarations head sort_of compare (trans_local Γ)
   ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) as [reduct|] eqn:prepared.
 - pose proof (not_fixed := template_singleton_preparation_no_fixed_point wfΣ hInj hNorm hComparison
     translated universes n comparisons d typed sorted nonproof prepared).
   rw template_whnf_case_next in read.
   rw (template_singleton_prepared_evaluation _ _ _ _ _ _ _ _ _ _ _ prepared) not_fixed in read.
   destruct (template_singleton_preparation_progress wfΣ hInj hNorm hComparison translated universes n
     comparisons d typed prepared) as [[result [[step typed_result] erased]]].
   rw -erased in read.
   pose proof (converted := template_certified_step_conversion wfΣ hNorm hInj hComparison step typed).
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof converted read).
 -
 pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
   d.(D.ic_declared) d.(D.ic_constraints) typed).
 destruct parts as [returned [scrutinee [side rest]]].
 destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
   as [rawmd [rawid [[block body] lookup]]].
 rw template_whnf_case_next in read. fold trans in read.
 unfold template_case_step in read.
 unfold template_singleton_prepare in prepared.
 rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) d.(D.ic_relevance) in read, prepared.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ body) d.(D.ic_one_constructor)
   (f_equal (map template_erased_branch) d.(D.ic_one_branch))
   (template_singleton_permission d rawid body) in read, prepared.
 cbn [map] in read, prepared.
 try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in read, prepared.
 destruct (template_singleton_motive wfΣ d typed block body) as [R [motive left]].
 rw motive in read, prepared.
 destruct (template_singleton_branch_type wfΣ d typed block body) as [B [branch right]].
 cbn [template_erased_branch] in read, prepared.
 rw branch in read. rw branch in prepared.
 rw -(template_singleton_context_trans d) trans_local_length -trans_lift in read.
 rw -(template_singleton_context_trans d) trans_local_length -trans_lift in prepared.
 fold trans in read, prepared.
 set (Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1) in *.
 rw (template_compare_types_at_sort declarations universes n _ p.(psort)) in read, prepared.
 destruct (compare (trans_local (D.ic_context d)) (Ast.tSort p.(psort)) (Sort.super p.(psort))
     (trans (lift0 #|Δ| R)) (trans B)) as [accepted|] eqn:compared; [|discriminate].
 rw template_constructor_proof_fields in read, prepared.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl)) eqn:fields.
 2: { cbn in read.
   pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
   cbn [map] in raw_branches. rw -raw_branches in read. injection read as <-.
   destruct (template_singleton_data_fields_whne wfΣ hNorm hInj hComparison d typed fields) as [neutral].
   exact (template_whnf_origin_self typed (D.dn_whnf_ne Σ Γ _ neutral) eq_refl). }
 cbn in read, prepared.
   destruct accepted.
   + destruct (template_singleton_reduct_trans d) as [substitution [computed reduct]].
     rw trans_local_length in computed. rw computed /= reduct in prepared. discriminate.
   + pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
     cbn [map] in raw_branches. rw -raw_branches in read. injection read as <-.
     pose proof (Ltyped := (cumul_typing wfΣ _ Conv _ _ _ left).2).
     destruct (template_singleton_runtime_rejection_whnf wfΣ hNorm hInj hComparison compare complete
       d typed left right Ltyped compared) as [normal].
     exact (template_whnf_origin_self typed normal eq_refl).
Qed.


Theorem template_irrelevant_case_whnf_origin_step {Γ ci p c brs T source_sort raw md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (irrelevant : id.(ind_relevance) = Irrelevant)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) : ∥ template_whnf_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (template_relevant_irrelevant_case_shape wfΣ hNorm typed sorted nonproof declared irrelevant)
   as [[constructors branches]|[d]].
 - subst brs.
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   rw template_whnf_case_next /template_case_step in read. fold trans in read.
   rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) irrelevant
     (template_translated_inductive_constructors _ _ _ _ _ _ body) constructors in read.
   change (Some (trans (tCase ci p c [])) = Some raw) in read. injection read as <-.
   eapply template_whnf_origin_self; [exact typed| |reflexivity].
   apply D.dn_whnf_ne. eapply D.dn_whne_case_empty; eassumption || reflexivity.
 - exact (template_singleton_whnf_origin_step d typed sorted nonproof read).
Qed.
End SingletonHead.
End TemplateConversionWhnfSingleton.

(** * [TemplateConversionWhnfCases] *)
Module TemplateConversionWhnfCases.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certification of direct Template case evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionSimulations.TemplateConversionApplication TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import PCUICAlphaAdmissible.
Import PCUICNormalComparisonInduction.
Import PCUICComputationalNormalSound.
Import TemplateConversionWhnfSimulation TemplateConversionWhnfSingleton TemplateConversionWhnfRelevantCase.

Section CaseWhnfStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 template_compare_with n (template_compare_worker declarations universes n)
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 template_compare_with n (template_compare_worker declarations universes n)
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_case_whnf_origin_step {Γ ci p c brs T source_sort raw}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) : ∥ template_whnf_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
 destruct id.(ind_relevance) eqn:relevance.
 - exact (template_relevant_case_whnf_origin_step wfΣ hInj hNorm hComparison translated universes n strong_heads
     typed sorted nonproof declared relevance read).
 - exact (template_irrelevant_case_whnf_origin_step wfΣ hInj hNorm hComparison translated universes n
     comparisons complete strong_heads typed sorted nonproof declared relevance read).
Qed.
End CaseWhnfStep.
End TemplateConversionWhnfCases.

(** * [TemplateConversionProjectionRelevance] *)
From MetaRocq.PCUIC Require PCUICIrrelevantFields.
Module TemplateConversionProjectionRelevance.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Relevance of record scrutinees retained by primitive projections. *)
Import utils.
Import config BasicAst Universes.
Import PCUICIrrelevantFields.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.


Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.


Fixpoint template_assumption_sorts (ctx : context) : list sort :=
 match ctx with
 | [] => []
 | d :: tail => match d.(decl_body) with
   | None => d.(decl_sort) :: template_assumption_sorts tail
   | Some _ => template_assumption_sorts tail end
 end.

Lemma template_subst_context_sorts values k ctx :
 map decl_sort (subst_context values k ctx) = map decl_sort ctx.
Proof.
 induction ctx as [|d ctx ih]; [reflexivity|].
 rw subst_context_snoc /= ih. reflexivity.
Qed.

Lemma template_smash_context_sorts acc ctx :
 map decl_sort (smash_context acc ctx) = map decl_sort acc ++ template_assumption_sorts ctx.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in acc |- *.
 - now rw app_nil_r.
 - cbn [smash_context template_assumption_sorts]. rw ih template_subst_context_sorts. reflexivity.
 - cbn [smash_context template_assumption_sorts]. rw ih map_app /= -app_assoc. reflexivity.
Qed.

Lemma template_assumption_sorts_app ctx tail :
 template_assumption_sorts (ctx ++ tail) = template_assumption_sorts ctx ++ template_assumption_sorts tail.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.

Lemma template_assumption_sorts_length ctx :
 #|template_assumption_sorts ctx| = context_assumptions ctx.
Proof. induction ctx as [|[na [b|] A s] ctx ih]; cbn; now try rw ih. Qed.

Lemma template_sorts_local_ctx_assumptions {cf : checker_flags}
 (Σ : global_env_ext) Γ ctx us :
 sorts_local_ctx (lift_typing typing) Σ Γ ctx us -> template_assumption_sorts ctx = us.
Proof.
 induction ctx as [|[na [b|] A s] ctx ih] in us |- *; destruct us as [|u us]; cbn; try contradiction.
 - reflexivity.
 - intros [tail typed]. now apply ih.
 - intros [tail typed]. apply ih in tail. exact tail.
 - intros [tail [typed ->]]. f_equal. now apply ih.
Qed.

Lemma template_sprop_projection_field {cf : checker_flags} (Σ : global_env_ext) Γ params args us k d
 (sorted : sorts_local_ctx (lift_typing typing) Σ Γ args us)
 (proofs : forallb Sort.is_sprop us = true)
 (bound : k < context_assumptions args)
 (selected : nth_error (smash_context [] (args ++ params)) k = Some d) :
 Sort.is_sprop d.(decl_sort) = true.
Proof.
 pose proof (named := template_sorts_local_ctx_assumptions Σ Γ args us sorted).
 pose proof (mapped := f_equal (option_map decl_sort) selected).
 rw -nth_error_map template_smash_context_sorts /= template_assumption_sorts_app in mapped.
 rw nth_error_app1 in mapped; [now rw template_assumption_sorts_length|].
 rw named in mapped. cbn in mapped.
 apply forallb_All in proofs. exact (nth_error_all mapped proofs).
Qed.

Section ProjectionRelevance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_sprop_record_projection_sort {p md id cd pd}
 (declared : declared_projection Σ p md id cd pd)
 (irrelevant : id.(ind_sort) = sSProp) : Sort.is_sprop pd.(proj_sort) = true.
Proof.
 destruct (on_declared_projection (wfΣ := wfΣ) declared)
   as [[block ctors] [[[cargs projections] bound] field]].
 pose (body := (on_declared_inductive (wfΣ := wfΣ) (proj1 (proj1 declared))).2).
 pose proof (constructors := body.(onConstructors)).
 pose proof (size := All2_length constructors).
 rw ctors in size constructors.
 destruct body.(ind_cunivs) as [|cs [|cs' css]] eqn:universes; cbn in size; try lia.
 depelim constructors.
 pose proof (args_sorted := on_cargs o).
 assert (proof_relevance : id.(ind_relevance) = Irrelevant).
 { pose proof (compat := body.(ind_relevance_compat)). rw irrelevant in compat. now symmetry. }
 assert (allowed : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
 { intro s. rw (on_projs_elim _ _ _ _ _ _ projections). reflexivity. }
 assert (noindices : id.(ind_indices) = []).
 { apply length_zero_iff_nil. exact (on_projs_noidx _ _ _ _ _ _ projections). }
 pose proof (proof_fields := irrelevant_constructor_fields_no_indices (wfΣ := wfΣ)
   (proj1 (proj1 declared)) proof_relevance allowed (proj2 (proj1 declared)) noindices).
 pose proof (proofs := assumptions_prop_sorts args_sorted proof_fields).
 unfold on_projection in field.
 destruct (nth_error (smash_context [] (cd.(cstr_args) ++ md.(ind_params)))
   (context_assumptions cd.(cstr_args) - S p.(proj_arg))) as [d|] eqn:selected; [|contradiction].
 rw (on_proj_sort _ _ _ _ _ _ _ field).
 eapply template_sprop_projection_field; [exact args_sorted|exact proofs| |exact selected].
 lia.
Qed.

Lemma template_relevant_projection_scrutinee (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : Property1 Σ) {Γ p u pars s c T source_sort md id cd pd}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_projection Σ p md id cd pd) :
 Sort.is_sprop id.(ind_sort)@[u] = false.
Proof.
 destruct id.(ind_sort) eqn:ind_sort; try reflexivity.
 exfalso.
 pose proof (field := template_sprop_record_projection_sort declared ind_sort).
 destruct (inversion_tProj typed)
   as [md' [id' [cd' [pd' [declared' [cu [scrutinee [count [walk [canonical sorts]]]]]]]]]].
 destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared') as [-> [-> [-> ->]]].
 assert (proof_field : Sort.is_sprop pd'.(proj_sort)@[u] = true).
 { destruct pd'.(proj_sort); try discriminate field; reflexivity. }
 change (Sort.is_sprop (subst_instance_sort u pd'.(proj_sort)) = true) in proof_field.
 pose proof (same := PCUICNormalComplete.compare_sort_is_prop Conv _ _ sorts).
 assert (proof_sort : Sort.is_sprop s = true) by congruence.
 pose proof (principal := template_source_head_typing wfΣ typed
   (head_Proj Σ Γ p u pars s c md' id' cd' pd' declared')).
 eapply (PCUICNormalComplete.term_relevance_unique wfΣ hNorm hInj typed principal).
 - exists source_sort. split; [exact sorted|].
   destruct source_sort; try discriminate nonproof; reflexivity.
 - exists s. split; [exact canonical|].
   destruct s; try discriminate proof_sort; reflexivity.
Qed.
End ProjectionRelevance.
End TemplateConversionProjectionRelevance.

(** * [TemplateConversionWhnfProjection] *)
Module TemplateConversionWhnfProjection.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Weak-head certificates for Template projection evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.


Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.



Import PCUICSafeConversionView PCUICCertifiedHeadComputation PCUICCertifiedTypeComputation PCUICCertifiedNormalComputation TemplateConversionWhnfCaseShape.
Module C := TypingCertificates.

Section ProjectionShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Lemma template_projection_scrutinee_shape {Γ p u pars s c T source_sort}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (normal_c : D.whnf Σ Γ c) :
 ∥ D.whne Σ Γ c ∥ \/
 (∥ ∑ inst args, c = tConstruct p.(proj_ind) 0 inst args ∥ \/
  ∥ ∑ ds idx args, c = mkApps (tCoFix ds idx) args ∥).
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
 pose proof (certified_c := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_c _ scrutinee).
 destruct (@C.deep_type_normalization_in cf Σ hNorm _ _ _ _ typed sorted) as [nT [nt normalized]].
 destruct (certified_deep_normal_head normalized nonproof) as [target [reduction normal]].
 unfold C.whred in reduction. depelim reduction.
 - depelim normal; try head_absurd. depelim normal; try head_absurd.
   left. sq. exact (certified_whne_computation wfΣ hNorm hInj
       (certified_type_computation wfΣ hNorm hInj hComparison) _ _ _ normal scrutinee).
 - match goal with step : C.certified_derivation Σ (C.nj_step _ _ _) |- _ => depelim step end.
   all: try head_absurd.
   + right. right. sq. do 3 eexists. reflexivity.
   + right. left. sq. do 2 eexists. reflexivity.
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj certified_c reduction1).
Qed.
End ProjectionShape.

Import TemplateConversionProjectionRelevance TemplateConversionWhnfSimulation.
Section ProjectionWhnfStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_projection_whnf_origin_step {Γ p u pars s c T source_sort raw}
 (typed : typing Σ Γ (tProj p u pars s c) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tProj p u pars s c)) = Some raw) :
 ∥ template_whnf_origin Σ Γ (tProj p u pars s c) T raw ∥.
Proof.
 destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) scrutinee) as [old_sort sortedI].
 pose proof (canonicalI := template_source_head_typing wfΣ sortedI
   (head_Ind Σ Γ p.(proj_ind) u pars md id (proj1 (proj1 declared)))).
 pose proof (relevantI := template_relevant_projection_scrutinee wfΣ hNorm hInj typed sorted nonproof declared).
 rw template_whnf_projection_next in read. fold trans in read.
 destruct (head (trans_local Γ) (trans c)) as [rawc|] eqn:read_c; [|discriminate].
 destruct (strong_heads _ _ _ _ _ scrutinee canonicalI relevantI read_c)
   as [[c' [erased [converted normal_c']]]].
 pose proof (scrutinee' := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (congruence := ComputationalSoundness.projection_scrutinee_comparison_sound wfΣ typed
   (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
 pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ congruence).2).
 destruct (template_projection_scrutinee_shape wfΣ hNorm hInj hComparison typed' sorted nonproof normal_c')
   as [[neutral]|[[[inst [values source]]]|[[ds [idx [annotations source]]]]]].
 - destruct (AstUtils.decompose_app rawc) as [h args] eqn:decomposed.
   destruct h; try (injection read as <-; sq; exists (tProj p u pars s c'); split;
     [cbn [trans]; now rw erased|split; [exact congruence|apply D.dn_whnf_ne; now apply D.dn_whne_proj]]).
   + assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tConstruct ind idx u0, args)) by (now rw erased).
     destruct (template_trans_constructor_inv wfΣ hInj scrutinee' source_head)
       as [values [shape values_erased]]. subst c'.
     pose proof (absurd := PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral).
     discriminate absurd.
   + assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tCoFix mfix idx, args)) by (now rw erased).
     destruct (template_trans_cofix_spine_inv c' _ _ _ source_head)
       as [ds [annotations [[shape definitions] arguments]]]. subst c'.
     exfalso. exact (PCUICDeepNormalDeterminism.whne_not_mkApps_cofix _ _ _ _ neutral).
 - subst c'. rw -erased in read.
   change (trans (tConstruct p.(proj_ind) 0 inst values)) with
     (Ast.mkApps (Ast.tConstruct p.(proj_ind) 0 inst) (map trans values)) in read.
   rw (AstUtils.decompose_app_mkApps (Ast.tConstruct p.(proj_ind) 0 inst) _ eq_refl) ReflectEq.eqb_refl nth_error_map in read.
   destruct (nth_error values (p.(proj_npars) + p.(proj_arg))) as [field|] eqn:selected;
     [|discriminate]. cbn [option_map] in read.
   pose proof (step := template_head_contraction_sound wfΣ hInj
     (template_head_constructor_projection Σ Γ p u pars s values inst field selected) typed').
   assert (to_field : cumulSpec0 typing Σ Γ Conv (tProj p u pars s c) field T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof to_field read).
 - subst c'. rw -erased trans_mkApps in read.
   change (trans (tCoFix ds idx)) with (Ast.tCoFix (map template_erased_definition ds) idx) in read.
   rw (AstUtils.decompose_app_mkApps (Ast.tCoFix (map template_erased_definition ds) idx) _ eq_refl) trans_unfold_cofix in read.
   destruct (unfold_cofix ds idx) as [[rarg body]|] eqn:unfolded; [|discriminate].
   cbn [option_map] in read. rw -trans_mkApps in read.
   change (head (trans_local Γ) (trans (tProj p u pars s (mkApps body annotations))) = Some raw) in read.
   pose proof (step := ComputationalSoundness.cofix_projection_comparison_sound wfΣ typed' unfolded).
   assert (to_body : cumulSpec0 typing Σ Γ Conv (tProj p u pars s c)
       (tProj p u pars s (mkApps body annotations)) T).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
   exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof to_body read).
Qed.
End ProjectionWhnfStep.
End TemplateConversionWhnfProjection.

(** * [TemplateConversionWhnfStep] *)
Module TemplateConversionWhnfStep.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** One fuel step of weak-head certification for every source term. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionSimulations.TemplateConversionApplication TemplateConversionAgreements.TemplateConversionCaseSimulation.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import PCUICAlphaAdmissible.
Import PCUICNormalComparisonInduction.
Import PCUICComputationalNormalSound.
Import TemplateConversionWhnfSimulation TemplateConversionWhnfSingleton TemplateConversionWhnfRelevantCase TemplateConversionWhnfProjection TemplateConversionWhnfApplication TemplateConversionWhnfCases.

Section WhnfStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 template_compare_with n (template_compare_worker declarations universes n)
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 template_compare_with n (template_compare_worker declarations universes n)
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_whnf_origin_step {Γ t A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (read : template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct t; try solve [eapply template_whnf_origin_simple_step;
   [exact wfΣ|exact translated|exact strong_heads|exact typed|exact sorted|exact nonproof|exact I|exact read]].
 - exact (template_application_whnf_origin_step wfΣ hInj hNorm hComparison declarations universes n
     strong_heads typed sorted nonproof read).
 - exact (template_case_whnf_origin_step wfΣ hInj hNorm hComparison translated universes n
     comparisons complete strong_heads typed sorted nonproof read).
 - exact (template_projection_whnf_origin_step wfΣ hInj hNorm hComparison universes n
     strong_heads typed sorted nonproof read).
Qed.
End WhnfStep.
End TemplateConversionWhnfStep.

(** * [TemplateConversionCompleteness] *)
Module TemplateConversionCompleteness.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Agreement of every returned direct Template verdict with declarative conversion. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import PCUICConversionCongruence TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive.

Import PCUICNormalComparisonInduction.
Import TemplateConversionTermPositive TemplateConversionWorkerPositive TemplateConversionAgreements.TemplateConversionNeutralPositive TemplateConversionAgreements.TemplateConversionEvaluation TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.


Import TemplateConversionPositiveSoundness TemplateConversionTermAgreement TemplateConversionAgreements.TemplateConversionHeadAgreement TemplateConversionWhnfStep TemplateConversionWhnfSimulation TemplateConversionAgreements.TemplateConversionAgreement.
Record template_complete_at {cf : checker_flags} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (fuel : nat) : Prop := {
 template_complete_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
   Sort.is_sprop s = false ->
   template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_whnf_origin Σ Γ t A raw ∥;
 template_complete_terms : forall Γ A s t u answer,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel)
     (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true;
 template_complete_neutrals : forall Γ t u A B answer,
   typing Σ Γ t A -> typing Σ Γ u B ->
   template_head_ready (trans t) -> template_head_ready (trans u) ->
   template_declarative_head_agree Σ Γ t u ->
   template_compare_neutral declarations (template_constraint_universes Σ) fuel (trans_local Γ)
     (trans t) (trans u) = Some answer -> answer = true;
 template_complete_typed : forall Γ t u A B answer,
   typing Σ Γ t A -> typing Σ Γ u B -> cumulSpec0 typing Σ Γ Conv t u A ->
   template_compare_typed fuel (template_infer declarations (template_constraint_universes Σ) fuel)
     (template_sort declarations (template_constraint_universes Σ) fuel)
     (template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel))
     (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true
}.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardCondition.GuardCheckerCorrect cf)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** Successful comparison of convertible inputs cannot return [false].
    This theorem does not assert that a fuel-limited call returns a verdict. *)
Theorem template_conversion_complete_on_return fuel : template_complete_at Σ declarations fuel.
Proof.
 induction fuel as [|n [strong_heads complete head_complete typed_complete]].
 - constructor.
   + intros; discriminate.
   + intros Γ A s t u answer sorted left right converted computed.
     unfold template_compare_with in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u)); [now injection computed|].
     destruct (Sort.is_sprop s); [now injection computed|discriminate].
   + intros Γ t u A B answer left right ready_t ready_u agreement computed.
     change ((if TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u) then Some true else None) = Some answer) in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u));
       [now injection computed|discriminate].
   + intros Γ t u A B answer left right converted computed.
     unfold template_compare_typed in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u));
       [now injection computed|discriminate].
 - destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated n)
     as [heads readers sorts terms types neutrals typed].
   assert (new_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
     Sort.is_sprop s = false -> template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw ->
     ∥ template_whnf_origin Σ Γ t A raw ∥).
   { intros Γ t A s raw left sorted nonproof read.
     exact (template_whnf_origin_step wfΣ hInj hNorm hComparison translated universes n
       terms complete strong_heads left sorted nonproof read). }
   assert (new_neutrals : forall Γ t u A B answer,
     typing Σ Γ t A -> typing Σ Γ u B ->
     template_head_ready (trans t) -> template_head_ready (trans u) ->
     template_declarative_head_agree Σ Γ t u ->
     template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true).
   { intros Γ t u A B answer left right ready_t ready_u agreement read.
     exact (template_head_agreement_step wfΣ hInj hNorm translated n heads readers sorts complete terms types neutrals
       head_complete left right ready_t ready_u agreement read). }
   assert (new_terms : forall Γ A s t u answer,
     typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     cumulSpec0 typing Σ Γ Conv t u A ->
     template_compare_with (S n) (template_compare_worker declarations universes (S n))
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true).
   { intros Γ A s t u answer sorted left right converted computed.
     unfold template_compare_with in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u)); [now injection computed|].
     destruct (Sort.is_sprop s) eqn:nonproof; [now injection computed|].
     rw template_compare_worker_step in computed.
     exact (template_compare_step_terms_agree wfΣ hInj hNorm hComparison translated _ _
       (fun Δ X sx rx x y b sorted same l r cv c => complete Δ X sx x y b sorted l r cv
         (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c))
       (fun Δ X Y sx b l r cv c => complete Δ (tSort sx) (Sort.super sx) X Y b
         (type_Sort Σ Δ sx (typing_wf_local l) (typing_wf_sort wfΣ l)) l r cv
         (eq_trans (eq_sym (template_compare_types_at_sort declarations universes n _ sx _ _)) c))
       head_complete
       _ strong_heads (template_whnf_head_ready declarations universes n) sorted nonproof left right converted computed). }
   destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated (S n))
     as [p_heads new_readers new_sorts p_terms p_types p_neutrals p_typed].
   constructor; try assumption.
   intros Γ t u A B answer left right converted computed.
   eapply (template_compare_typed_agrees wfΣ (S n) _ _ _ new_readers new_sorts);
     [|exact new_terms|exact left|exact right|exact converted|exact computed].
   intros Δ X Y sx sy b typedX typedY compared read.
   assert (sort_sort : typing Σ Δ (tSort sx) (tSort (Sort.super sx)))
     by (eapply type_Sort; [exact (typing_wf_local typedX)|exact (typing_wf_sort wfΣ typedX)]).
   exact (new_terms _ _ _ _ _ _ sort_sort typedX (cumul_typing wfΣ _ Conv _ _ _ compared).2 compared read).
Qed.

Theorem template_direct_verdict fuel {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 split.
 - intro accepted. subst answer.
   exact (template_direct_acceptance_sound wfΣ hInj hNorm hComparison guards compatible translated fuel sorted left right computed).
 - intros [converted].
   destruct (template_conversion_complete_on_return fuel) as [heads terms neutrals typed].
   exact (terms _ _ _ _ _ _ sorted left right converted computed).
Qed.

Theorem template_direct_certified_agreement fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
 destruct left as [left], right as [right], sorted as [sorted].
 exact (template_direct_verdict fuel sorted left right computed).
Qed.

Corollary template_direct_rejection_sound fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some false) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False.
Proof.
 intro converted. discriminate ((proj2 (template_direct_verdict fuel sorted left right computed)) converted).
Qed.

Theorem template_typed_verdict fuel {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (computed : template_compare_typed fuel (template_infer declarations universes fuel)
   (template_sort declarations universes fuel)
   (template_compare_with fuel (template_compare_worker declarations universes fuel))
   (trans_local Γ) (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 split.
 - intro accepted. subst answer.
   destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated fuel)
     as [heads readers sorts terms types neutrals typed].
   exact (typed _ _ _ _ _ left right computed).
 - intros [converted].
   destruct (template_conversion_complete_on_return fuel) as [heads terms neutrals typed].
   exact (typed _ _ _ _ _ _ left right converted computed).
Qed.

Corollary template_typed_certified_agreement fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : template_compare_typed fuel (template_infer declarations universes fuel)
   (template_sort declarations universes fuel)
   (template_compare_with fuel (template_compare_worker declarations universes fuel))
   (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
 destruct left as [left], right as [right]. exact (template_typed_verdict fuel left right computed).
Qed.

Theorem template_inferred_verdict fuel {Γ t u A s answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s))
 (computed : infer_template_conversion declarations universes fuel (trans_local Γ)
   (trans t) (trans u) = Some answer) : template_verdict Σ Γ A t u answer.
Proof.
 destruct (template_conversion_positive_sound wfΣ hInj hNorm hComparison guards compatible translated fuel)
   as [heads readers sorts terms types neutrals typed].
 unfold infer_template_conversion in computed.
 destruct (template_infer declarations universes fuel (trans_local Γ) (trans t))
   as [rawC|] eqn:read; [|discriminate].
 destruct (readers _ _ _ _ left read) as [[C [erased inferred]]].
 rw -erased in computed.
 destruct (template_sort declarations universes fuel (trans_local Γ) (trans C))
   as [read_s|] eqn:read_sort; [|discriminate].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sortC sortedC].
 destruct (sorts _ _ _ _ sortedC read_sort) as [readC].
 pose proof (compared_types := ComputationalSoundness.typing_types_comparison wfΣ left inferred sorted).
 assert (right_at_C : typing Σ Γ u C).
 { eapply type_Cumul; [exact right|exact (cumul_typing wfΣ _ Conv _ _ _ compared_types).2|exact compared_types]. }
 apply (proj2 (template_verdict_retype wfΣ left inferred)).
 exact (template_direct_verdict fuel readC inferred right_at_C computed).
Qed.

Corollary template_inferred_certified_agreement fuel {Γ A s t u answer}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : infer_template_conversion declarations universes fuel (trans_local Γ)
   (trans t) (trans u) = Some answer) :
 answer = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted).
Proof.
 apply (proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
 destruct left as [left], right as [right], sorted as [sorted].
 exact (template_inferred_verdict fuel left right sorted computed).
Qed.

Corollary template_direct_fuel_consistent fuel other_fuel {Γ A s t u answer other_answer}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some answer)
 (other_computed : isconv_template_direct declarations universes other_fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some other_answer) : answer = other_answer.
Proof.
 pose proof (first := template_direct_certified_agreement fuel (sq left) (sq right) (sq sorted) computed).
 pose proof (second := template_direct_certified_agreement other_fuel (sq left) (sq right) (sq sorted) other_computed).
 congruence.
Qed.

Corollary template_whnf_certified fuel {Γ t A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (computed : template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct (template_conversion_complete_on_return fuel) as [heads terms neutrals compared].
 exact (heads _ _ _ _ _ typed sorted nonproof computed).
Qed.
End Completeness.
End TemplateConversionCompleteness.

(** * [TemplateConversionLocalModel] *)
From MetaRocq.SafeChecker Require TemplateConversionPartial PartialFixpointGraph.
From Partial Require Util Partial PFix.
Module TemplateConversionLocalModel.
Arguments existT {A P}.
(** Local evaluator semantics. These rules describe finite executions and
    partial results; they make no assumption of termination. *)
Import TemplateConversion TemplateConversionPartial PartialFixpointGraph.

Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".

(** Comparison and neutral comparison can use split contexts. Inductive
    type reading can additionally consult staged signatures. These three
    operations are supplied by the model; other local steps are shared. *)
Definition template_local_request (q : template_request) : bool :=
 match q with
 | request_compare _ _ _ _ _ | request_neutral _ _ _
 | request_infer _ (Ast.tInd _ _) => false
 | _ => true
 end.

Class template_local_model (declarations : Ast.Env.global_declarations)
 (universes : template_universe_comparison) := {
 template_local_call : forall q, template_response q -> Prop;
 template_local_exec : forall {X}, orec template_request template_response X -> X -> Prop;
 template_local_functional : forall q x y,
   template_local_call q x -> template_local_call q y -> x = y;
 template_local_ret : forall X (x : X), template_local_exec (o_ret x) x;
 template_local_ret_inv : forall X (x y : X), template_local_exec (o_ret x) y -> x = y;
 template_local_rec : forall X q (k : template_response q -> orec template_request template_response X) x y,
   template_local_call q x -> template_local_exec (k x) y -> template_local_exec (o_rec q k) y;
 template_local_rec_inv : forall X q (k : template_response q -> orec template_request template_response X) y,
   template_local_exec (o_rec q k) y ->
   exists x, template_local_call q x /\ template_local_exec (k x) y;
 template_local_bind : forall X Y (tree : orec template_request template_response X)
   (k : X -> orec template_request template_response Y) x y,
   template_local_exec tree x -> template_local_exec (k x) y ->
   template_local_exec (orec_bind tree k) y;
 template_local_bind_inv : forall X Y (tree : orec template_request template_response X)
   (k : X -> orec template_request template_response Y) y,
   template_local_exec (orec_bind tree k) y ->
   exists x, template_local_exec tree x /\ template_local_exec (k x) y;
 template_local_step : forall q result, template_local_request q = true ->
   (template_local_call q result <-> template_local_exec (TemplatePartial.step declarations universes q) result);
 template_local_run : forall q, partial (template_response q);
 template_local_run_graph : forall q (h : defined (template_local_run q)),
   template_local_call q (value (template_local_run q) h);
 template_local_graph_value : forall q result,
   template_local_call q result -> template_local_run q ↦ result
}.

Arguments template_local_call {declarations universes template_local_model} q _.
Arguments template_local_exec {declarations universes template_local_model X} _ _.
Arguments template_local_functional {declarations universes template_local_model} q x y _ _.
Arguments template_local_ret {declarations universes template_local_model X} x.
Arguments template_local_ret_inv {declarations universes template_local_model X} x y _.
Arguments template_local_rec {declarations universes template_local_model X} q k x y _ _.
Arguments template_local_rec_inv {declarations universes template_local_model X} q k y _.
Arguments template_local_bind {declarations universes template_local_model X Y} tree k x y _ _.
Arguments template_local_bind_inv {declarations universes template_local_model X Y} tree k y _.
Arguments template_local_step {declarations universes template_local_model} q result _.
Arguments template_local_run {declarations universes template_local_model} q.
Arguments template_local_run_graph {declarations universes template_local_model} q h.
Arguments template_local_graph_value {declarations universes template_local_model} q result _.

Section Steps.
Context {declarations universes} `{model : template_local_model declarations universes}.
Lemma template_local_returns_graph q (local : template_local_request q = true) result :
 template_local_exec (TemplatePartial.step declarations universes q) result -> template_local_call q result.
Proof. apply (proj2 (template_local_step q result local)). Qed.
Lemma template_local_graph_returns q (local : template_local_request q = true) result :
 template_local_call q result -> template_local_exec (TemplatePartial.step declarations universes q) result.
Proof. apply (proj1 (template_local_step q result local)). Qed.
End Steps.

#[global] Instance template_partial_local_model declarations universes :
 template_local_model declarations universes.
Proof.
 refine {| template_local_call := graph (TemplatePartial.step declarations universes);
   template_local_exec := fun X => @orec_returns _ _ (TemplatePartial.step declarations universes) X;
   template_local_run := template_partial_run declarations universes |}.
 - apply graph_functional.
 - intros. constructor.
 - intros. eapply orec_returns_ret_inv; eassumption.
 - intros. econstructor; eassumption.
 - intros. eapply orec_returns_call_inv; eassumption.
 - intros. eapply orec_returns_bind; eassumption.
 - intros. eapply orec_returns_bind_inv; eassumption.
 - intros q result local. split; [apply orec_graph_returns|apply orec_returns_graph].
 - apply template_partial_run_graph.
 - apply template_partial_graph_value.
Defined.

(** Constructors for intermediate executions after selecting a local model. *)
Ltac template_local_constructor := first [apply template_local_ret | constructor].

Ltac template_local_execution :=
 lazymatch goal with
 | |- @template_local_call ?declarations ?universes ?model ?q ?result =>
   apply (@template_local_returns_graph declarations universes model q eq_refl result)
 end.
Ltac template_local_unfold execution :=
 lazymatch type of execution with
 | @template_local_call ?declarations ?universes ?model ?q ?result =>
   apply (@template_local_graph_returns declarations universes model q eq_refl result) in execution
 end.
End TemplateConversionLocalModel.

(** * [TemplateConversionErasureCoherence] *)
Module TemplateConversionErasureCoherence.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Structural coherence of erasure for already well-typed annotations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionSimulations.TemplateConversionReduction TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionSyntactic TemplateSyntaxEquality TemplateElaborationCompleteness PCUICConversionCongruence.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_flat_decomposition raw (flat : template_flat_application raw) :
 Ast.isApp (AstUtils.decompose_app raw).1 = false /\
 raw = Ast.mkApps (AstUtils.decompose_app raw).1 (AstUtils.decompose_app raw).2.
Proof.
 destruct raw; cbn [AstUtils.decompose_app template_flat_application fst snd] in *;
   try (split; reflexivity).
 destruct flat as [head nonempty]. split; [exact head|].
 destruct args; [contradiction|]. destruct raw; try reflexivity; discriminate head.
Qed.

Lemma template_flat_application_injective f g a b
 (left : template_flat_application f) (right : template_flat_application g)
 (same : Ast.mkApps f [a] = Ast.mkApps g [b]) : f = g /\ a = b.
Proof.
 destruct (template_flat_decomposition f left) as [headL shapeL].
 destruct (template_flat_decomposition g right) as [headR shapeR].
 destruct (AstUtils.decompose_app f) as [h xs] eqn:df.
 destruct (AstUtils.decompose_app g) as [k ys] eqn:dg.
 cbn [fst snd] in headL, headR, shapeL, shapeR.
 pose proof (f_equal AstUtils.decompose_app same) as decomposed.
 rw shapeL shapeR !AstUtils.mkApps_app in decomposed.
 rw (AstUtils.decompose_app_mkApps h (xs ++ [a]) ltac:(now rw headL))
   (AstUtils.decompose_app_mkApps k (ys ++ [b]) ltac:(now rw headR)) in decomposed.
 injection decomposed as heads args. apply app_inj_tail in args as [prefixes arguments].
 split; [now rw shapeL shapeR heads prefixes|exact arguments].
Qed.

Section Coherence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_let_heterogeneous_conversion Γ na na' s s' value value' A A' body body' B B'
 (annots : eq_binder_annot na na')
 (domains : template_heterogeneous_conversion Σ Γ A A')
 (values : template_heterogeneous_conversion Σ Γ value value')
 (bodies : template_heterogeneous_conversion Σ (Γ ,, vdef na s value A) body body') :
 template_heterogeneous_conversion Σ Γ
   (tLetIn na s value A body B) (tLetIn na' s' value' A' body' B').
Proof.
 intros T U left right.
 destruct (inversion_tLetIn left) as [sB [declL [codL bodyL]]].
 destruct (inversion_tLetIn right) as [sB' [declR [codR bodyR]]].
 pose proof (domainL := judge_type_sorting declL).
 pose proof (domainR := judge_type_sorting declR).
 destruct (domains _ _ domainL domainR) as [types].
 destruct (values _ _ (unlift_TermTyp declL) (unlift_TermTyp declR)) as [definitions].
 pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
   (cumul_typing wfΣ _ Conv _ _ _ types).2 domainR).
 pose proof (commonBody := alpha_vdef_typ (wfΣ := wfΣ) annots sorts
   declL declR types definitions bodyR).
 destruct (bodies _ _ bodyL commonBody) as [convertedBody].
 pose proof (codomains := ComputationalSoundness.typing_types_comparison wfΣ
   (cumul_typing wfΣ _ Conv _ _ _ convertedBody).2 commonBody codL).
 apply sq. eapply conversion_retype; [exact wfΣ| |exact left].
 eapply cumul_LetIn; try eassumption.
 exact (typing_wf_sort wfΣ domainR).
Qed.
Lemma template_erasure_nonapplication_head t (ordinary : isApp t = false) :
 (AstUtils.decompose_app (trans t)).1 = template_origin_head t.
Proof.
 rw (template_origin_trans t ordinary).
 rw (AstUtils.decompose_app_mkApps (template_origin_head t) (map trans (template_origin_prefix t)) ltac:(now rw (template_origin_head_not_app t ordinary))).
 reflexivity.
Qed.


Lemma template_erasure_list_coherence xs ys Γ
 (ih : All (fun t => forall u Γ, trans t = trans u ->
   template_heterogeneous_conversion Σ Γ t u) xs)
 (same : map trans xs = map trans ys) :
 All2 (template_heterogeneous_conversion Σ Γ) xs ys.
Proof.
 induction ih in ys, same |- *; destruct ys; try discriminate same; constructor.
 - cbn in same. injection same as head tail. exact (p _ _ head).
 - cbn in same. injection same as head tail. exact (IHih _ tail).
Qed.

(** Erased typing caches are determined up to conversion by the two source
    typings. Recursive blocks reuse their existing guards; no reconstruction
    compatibility condition is needed. *)
Theorem template_erasure_structural_coherence t :
 forall u Γ, trans t = trans u -> template_heterogeneous_conversion Σ Γ t u.
Proof.
 induction t using term_forall_list_ind;
 intros other Γ erased T U left right;
 pose proof (supportedL := template_source_supported left);
 pose proof (supportedR := template_source_supported right);
 pose proof (appsL := template_source_application_origin wfΣ hInj left);
 pose proof (appsR := template_source_application_origin wfΣ hInj right);
 rw erased in appsL;
 lazymatch type of left with typing _ _ ?source _ =>
 assert (apps : isApp source = isApp other) by congruence;
 try (assert (heads : template_origin_head source = template_origin_head other)
   by (rw -(template_erasure_nonapplication_head source eq_refl)
          -(template_erasure_nonapplication_head other ltac:(symmetry; exact apps)); congruence))
 end;
 destruct other; cbn [isApp] in apps; try discriminate apps; try contradiction;
 try (cbn [template_origin_head trans] in heads; try discriminate heads).
 all: try solve [injection heads; intros; subst; apply sq; now apply cumul_Refl].
 - injection heads as names domains codomains. subst na.
   eapply (template_product_heterogeneous_conversion wfΣ hInj hNorm eq_refl
     (IHt1 _ _ domains) (IHt2 _ _ codomains)); eassumption.
 - injection heads as names domains bodies. subst na.
   eapply (template_lambda_heterogeneous_conversion wfΣ hInj hNorm eq_refl
     (IHt1 _ _ domains) (IHt3 _ _ bodies)); eassumption.
 - injection heads as names values domains bodies. subst na.
   eapply (template_let_heterogeneous_conversion _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl
     (IHt2 _ _ domains) (IHt1 _ _ values) (IHt3 _ _ bodies)); eassumption.
 - cbn [trans] in erased.
   destruct (template_flat_application_injective _ _ _ _
      (template_flat_trans t3) (template_flat_trans other3) erased) as [functions arguments].
   eapply (template_application_heterogeneous_conversion wfΣ hInj
     (a := mk_app_annot n sA sB t1 t2 t4)
     (b := mk_app_annot na sA0 sB0 other1 other2 other4)
     (IHt3 _ _ functions) (IHt4 _ _ arguments)); eassumption.
 - injection heads as inds instances. subst ind ui.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   exact (template_inductive_heterogeneous_conversion wfΣ
     (template_erasure_list_coherence _ _ Γ X arguments) _ _ left right).
 - injection heads as inds indices instances. subst ind n0 ui.
   pose proof (decomposed := f_equal AstUtils.decompose_app erased).
   cbn [trans] in decomposed.
   rw !AstUtils.decompose_app_mkApps in decomposed; try reflexivity.
   injection decomposed as arguments.
   exact (template_constructor_heterogeneous_conversion wfΣ
     (template_erasure_list_coherence _ _ Γ X arguments) _ _ left right).
 - injection heads as cases instances parameters contexts returns indices scrutinees branches.
   subst indn. destruct X as [parsIH [indsIH [contextIH returnIH]]].
   eapply (template_case_heterogeneous_conversion wfΣ hInj hNorm
     (IHt _ _ scrutinees) (fun Δ => returnIH _ Δ returns)); [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X0 as [|br bs [branchContextIH bodyIH] tailIH ih] in brs, branches |- *;
     destruct brs; try discriminate branches; constructor.
   + cbn in branches. injection branches as names bodies tail.
     exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in branches. injection branches as names bodies tail. exact (ih _ tail).
 - injection heads as projections scrutinees. subst p.
   exact (template_projection_heterogeneous_conversion wfΣ hInj
     (IHt _ _ scrutinees) _ _ left right).
 - injection heads as definitions selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm false);
     [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X as [|d ds [typeIH bodyIH] tailIH ih] in mfix, definitions |- *;
     destruct mfix; try discriminate definitions; constructor.
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     unfold template_recursive_components. split; [exact recursive|].
     split; [now rw names|]. split.
     * exact (typeIH _ _ types).
     * exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     exact (ih _ tails).
 - injection heads as definitions selected. subst idx.
   eapply (template_recursive_heterogeneous_conversion wfΣ hInj hNorm true);
     [|exact left|exact right].
   clear left right erased supportedL supportedR appsL appsR apps.
   induction X as [|d ds [typeIH bodyIH] tailIH ih] in mfix, definitions |- *;
     destruct mfix; try discriminate definitions; constructor.
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     unfold template_recursive_components. split; [exact recursive|].
     split; [now rw names|]. split.
     * exact (typeIH _ _ types).
     * exact (fun Δ => bodyIH _ Δ bodies).
   + cbn in definitions. injection definitions as names types bodies recursive tails.
     exact (ih _ tails).




Qed.
End Coherence.
End TemplateConversionErasureCoherence.

Export TemplateConversionReaderProgress TemplateConversionWorkerPositive TemplateConversionTermPositive TemplateConversionPositiveSoundness TemplateConversionPositiveHeadAgreement TemplateConversionWorkerAgreement TemplateConversionPositiveAgreement TemplateConversionOpaqueHeads TemplateConversionWhnfSimulation TemplateConversionTermAgreement TemplateConversionWhnfCaseShape TemplateConversionWhnfApplication TemplateConversionWhnfRelevantCase TemplateConversionErasedHeadOrder TemplateConversionWhnfCaseGuard TemplateConversionSingletonPreparation TemplateConversionWhnfSingleton TemplateConversionWhnfCases TemplateConversionProjectionRelevance TemplateConversionWhnfProjection TemplateConversionWhnfStep TemplateConversionCompleteness TemplateConversionLocalModel TemplateConversionErasureCoherence.
