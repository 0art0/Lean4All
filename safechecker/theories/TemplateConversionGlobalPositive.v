(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for saturated inductive and constructor heads. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.


From MetaRocq.SafeChecker Require Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionReadiness.

Definition template_global_head_agree {cf : checker_flags} (Σ : global_env_ext) h g : Prop :=
 match h,g with
 | Ast.tInd i u, Ast.tInd j v => i = j /\ cmp_universe_instance (compare_universe Σ Conv) u v
 | Ast.tConstruct i k u, Ast.tConstruct j l v =>
     i = j /\ k = l /\ cmp_universe_instance (compare_universe Σ Conv) u v
 | _,_ => False
 end.

Section GlobalMetadata.
Context {cf : checker_flags} {Σ : global_env_ext}.
Lemma template_constraint_instance_accepts u v :
 (template_constraint_universes Σ).(template_instance_compare) u v = Some true ->
 cmp_universe_instance (compare_universe Σ Conv) u v.
Proof.
 intro computed. rw template_constraint_instance_eqb in computed.
 injection computed as accepted. now apply normal_instance_eqb_spec in accepted.
Qed.

Lemma template_global_head_agree_refl h (global : template_global_head h = true) :
 template_global_head_agree Σ h h.
Proof.
 destruct h; try discriminate global; cbn [template_global_head_agree];
   repeat split; try reflexivity; apply cmp_universe_instance_refl; intro z; reflexivity.
Qed.

Lemma template_neutral_global_heads declarations fuel Γ h g
 (left : template_global_head h = true) (right : template_global_head g = true)
 (computed : template_compare_neutral declarations (template_constraint_universes Σ) fuel Γ h g = Some true) :
 template_global_head_agree Σ h g.
Proof.
 destruct fuel as [|n]; cbn [template_compare_neutral] in computed;
   fold template_compare_neutral template_compare_worker template_whnf template_infer template_sort in computed.
 - destruct (TemplateSyntacticComparison.template_syntax_equal 0 h g) eqn:shortcut; [|discriminate].
   pose proof (same := template_global_syntax_equal _ _ _ left right shortcut).
   subst g. now apply template_global_head_agree_refl.
 - destruct (TemplateSyntacticComparison.template_syntax_equal (S n) h g) eqn:shortcut.
   + pose proof (same := template_global_syntax_equal _ _ _ left right shortcut).
     subst g. now apply template_global_head_agree_refl.
   + destruct h; try discriminate left; destruct g; try discriminate right;
       try discriminate computed.
     * destruct (eqb ind ind0) eqn:family; [|discriminate].
       apply ReflectEq.eqb_eq in family. split; [exact family|].
       exact (template_constraint_instance_accepts _ _ computed).
     * destruct (eqb ind ind0 && Nat.eqb idx idx0) eqn:metadata; [|discriminate].
       apply andb_true_iff in metadata as [family index].
       apply ReflectEq.eqb_eq in family. apply Nat.eqb_eq in index.
       split; [exact family|]. split; [exact index|].
       exact (template_constraint_instance_accepts _ _ computed).
Qed.

Lemma template_global_spine_ready h args (global : template_global_head h = true) :
 template_head_ready (Ast.mkApps h args).
Proof.
 destruct h; try discriminate global; apply template_head_ready_mkApps; reflexivity || exact I.
Qed.

Lemma template_neutral_global_spine_trace declarations n Γ h g xs ys
 (left : template_global_head h = true) (right : template_global_head g = true)
 (shortcut : TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.mkApps h xs) (Ast.mkApps g ys) = false)
 (computed : template_compare_neutral declarations (template_constraint_universes Σ) (S n) Γ
   (Ast.mkApps h xs) (Ast.mkApps g ys) = Some true) :
 template_global_head_agree Σ h g /\
 match xs,ys with
 | [],[] => True
 | _::_,_::_ => exists C,
     template_infer declarations (template_constraint_universes Σ) n Γ h = Some C /\
     template_compare_argument_spine
       (template_whnf declarations (template_constraint_universes Σ) n)
       (template_compare_with n (template_compare_worker declarations (template_constraint_universes Σ) n))
       Γ C xs ys = Some true
 | _,_ => False
 end.
Proof.
 destruct xs as [|x xs], ys as [|y ys].
 - split; [exact (template_neutral_global_heads _ _ _ _ _ left right computed)|exact I].
 - pose proof (tags := template_neutral_ready_tag _ _ _ _ _ _
     (template_global_spine_ready h [] left) (template_global_spine_ready g (y::ys) right) computed).
   destruct h; try discriminate left; destruct g; try discriminate right; discriminate tags.
 - pose proof (tags := template_neutral_ready_tag _ _ _ _ _ _
     (template_global_spine_ready h (x::xs) left) (template_global_spine_ready g [] right) computed).
   destruct h; try discriminate left; destruct g; try discriminate right; discriminate tags.
 - rw (template_global_mkApps h x xs left) (template_global_mkApps g y ys right)
     template_neutral_application_next in computed.
   rw (template_global_mkApps h x xs left) (template_global_mkApps g y ys right) in shortcut.
   rw shortcut in computed.
   destruct (template_compare_neutral declarations (template_constraint_universes Σ) n Γ h g)
     as [accepted|] eqn:heads; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (template_infer declarations (template_constraint_universes Σ) n Γ h)
     as [C|] eqn:read; [|discriminate].
   split; [exact (template_neutral_global_heads _ _ _ _ _ left right heads)|].
   exists C. split; [reflexivity|exact computed].
Qed.
End GlobalMetadata.

Section GlobalArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Let terms_at_relevance Γ A s r t u (sorted : typing Σ Γ A (tSort s))
 (same : Sort.is_sprop r = Sort.is_sprop s) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ :=
 terms Γ A s t u sorted left right
   (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) computed).

Theorem template_inductive_arguments_accepts {Γ ind u v args other A B md id}
 (left : typing Σ Γ (tInd ind u args) A) (right : typing Σ Γ (tInd ind v other) B)
 (declared : declared_inductive Σ ind md id)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (computed : template_compare_argument_spine head compare (trans_local Γ)
   (trans (subst_instance u id.(ind_type))) (map trans args) (map trans other) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tInd ind u args) (tInd ind v other) A ∥.
Proof.
 destruct (inversion_tInd left) as [md0 [id0 [context [declared0 [cu left_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> ->].
 destruct (inversion_tInd right) as [md0 [id0 [context' [declared1 [cv right_args]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> ->].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 assert (right_at_left : ctx_inst (typing Σ) Γ other (List.rev (ind_telescope md id u))).
 { unfold ind_telescope in right_args |- *.
   exact (ctx_inst_instances (conv_boundary_ind_lookup (wfΣ := wfΣ) declared) cv cu back context
     (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) right_args). }
 destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared cu) as [telescope_wf sort_wf].
 pose proof (body_sorted := type_Sort Σ (Γ ,,, ind_telescope md id u)
   (subst_instance u id.(ind_sort)) telescope_wf sort_wf).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).
 rw (template_inductive_arity wfΣ declared) in computed.
 destruct (template_compare_declared_arguments_accepts wfΣ hInj head compare heads terms_at_relevance
   args Γ _ other walk_left walk_right computed) as [pairs].
 sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
 eapply cumul_Ind; try eassumption.
 exact (ComputationalSoundness.cumul_ctx_inst_of_All2 left_args pairs).
Qed.

Theorem template_constructor_arguments_accepts {Γ ind k u v args other A B md id cd}
 (left : typing Σ Γ (tConstruct ind k u args) A) (right : typing Σ Γ (tConstruct ind k v other) B)
 (declared : declared_constructor Σ (ind,k) md id cd)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (computed : template_compare_argument_spine head compare (trans_local Γ)
   (trans (subst_instance u cd.(cstr_type))) (map trans args) (map trans other) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind k v other) A ∥.
Proof.
 destruct (inversion_tConstruct left) as [md0 [id0 [cd0 [context [declared0 [cu left_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)) as [-> [-> <-]].
 destruct (inversion_tConstruct right) as [md0 [id0 [cd0 [context' [declared1 [cv right_args]]]]]].
 destruct (declared_constructor_inj
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared1)) as [-> [-> <-]].
 assert (back : cmp_universe_instance (compare_universe Σ Conv) v u) by (now symmetry).
 pose proof (right_at_left := ComputationalSoundness.constructor_telescope_at_compared_instance wfΣ
   declared right cu back).
 pose proof (body_sorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared cu).
 pose proof (arity_sorted := type_annotated_prod (wfΣ := wfΣ) body_sorted).
 pose proof (walk_left := template_argument_types_of_telescope wfΣ Γ _ _ _ args left_args arity_sorted).
 pose proof (walk_right := template_argument_types_of_telescope wfΣ Γ _ _ _ other right_at_left arity_sorted).
 rw (template_constructor_arity wfΣ declared) in computed.
 destruct (template_compare_declared_arguments_accepts wfΣ hInj head compare heads terms_at_relevance
   args Γ _ other walk_left walk_right computed) as [pairs].
 sq. eapply (conv_retarget (wfΣ := wfΣ)); [|exact left].
 eapply cumul_Construct; try eassumption.
 exact (ComputationalSoundness.cumul_ctx_inst_of_All2 left_args pairs).
Qed.
End GlobalArguments.

Section NeutralGlobals.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_inductives_accepts {Γ ind ind' u v args other A B}
 (left : typing Σ Γ (tInd ind u args) A) (right : typing Σ Γ (tInd ind' v other) B)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tInd ind u args)) (trans (tInd ind' v other)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tInd ind u args) (tInd ind' v other) A ∥.
Proof.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (trans (tInd ind u args)) (trans (tInd ind' v other))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (template_neutral_global_spine_trace declarations n (trans_local Γ)
     (Ast.tInd ind u) (Ast.tInd ind' v) (map trans args) (map trans other)
     eq_refl eq_refl shortcut computed) as [[family instances] trace].
   subst ind'.
   destruct (inversion_tInd left) as [md [id [context [declared [cu arguments]]]]].
   destruct args as [|a args], other as [|b other]; try contradiction trace.
   + exact (template_inductive_arguments_accepts wfΣ hInj declarations n heads terms
       left right declared instances eq_refl).
   + destruct trace as [C [read checked]].
     destruct n as [|m]; [discriminate read|].
     rw (template_infer_bare_inductive wfΣ translated universes m Γ ind u md id declared) in read.
     injection read as <-.
     exact (template_inductive_arguments_accepts wfΣ hInj declarations (S m) heads terms
       left right declared instances checked).
Qed.

Theorem template_neutral_constructors_accepts {Γ ind ind' k l u v args other A B}
 (left : typing Σ Γ (tConstruct ind k u args) A) (right : typing Σ Γ (tConstruct ind' l v other) B)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind' l v other)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tConstruct ind k u args) (tConstruct ind' l v other) A ∥.
Proof.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind' l v other))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (template_neutral_global_spine_trace declarations n (trans_local Γ)
     (Ast.tConstruct ind k u) (Ast.tConstruct ind' l v) (map trans args) (map trans other)
     eq_refl eq_refl shortcut computed) as [[family [index instances]] trace].
   subst ind' l.
   destruct (inversion_tConstruct left) as [md [id [cd [context [declared [cu arguments]]]]]].
   destruct args as [|a args], other as [|b other]; try contradiction trace.
   + exact (template_constructor_arguments_accepts wfΣ hInj declarations n heads terms
       left right declared instances eq_refl).
   + destruct trace as [C [read checked]].
     destruct n as [|m]; [discriminate read|].
     rw (template_infer_constructor_type wfΣ translated universes m Γ ind k u md id cd declared cu) in read.
     injection read as <-.
     exact (template_constructor_arguments_accepts wfΣ hInj declarations (S m) heads terms
       left right declared instances checked).
Qed.
End NeutralGlobals.

Section NeutralLeaves.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations) (n : nat).
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_constants_accepts {Γ c d u v A B}
 (left : typing Σ Γ (tConst c u) A) (right : typing Σ Γ (tConst d v) B)
 (computed : template_compare_neutral declarations (template_constraint_universes Σ) (S n)
   (trans_local Γ) (trans (tConst c u)) (trans (tConst d v)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tConst c u) (tConst d v) A ∥.
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tConst c u) (Ast.tConst d v) then Some true else
   if eqb c d then (template_constraint_universes Σ).(template_instance_compare) u v
   else Some false) = Some true) in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tConst c u) (Ast.tConst d v)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (eqb c d) eqn:family; [|discriminate].
   apply ReflectEq.eqb_eq in family. subst d.
   pose proof (instances := template_constraint_instance_accepts _ _ computed).
   destruct (inversion_tConst left) as [decl [context [declared cu]]].
   destruct (const_node_data (sq wfΣ) declared (sq right)) as [[context' cv]].
   apply sq. eapply conv_retarget; [|exact left].
   eapply cumul_Const; eassumption.
Qed.
End NeutralLeaves.
