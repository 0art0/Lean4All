(* Distributed under the terms of the MIT license. *)
(** Acceptance and agreement of comparisons: matches, singletons, recursive blocks, neutrals.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPositive] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateMetadataCompleteness TemplateElaborationCompleteness PCUICFixArgumentRelevance.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
Module TemplateConversionPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for direct comparison wrappers and application spines. *)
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
Import PCUICFixArgumentRelevance.

Section PositiveWrappers.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable (fuel : nat).
Variable (infer : Ast.Env.context -> Ast.term -> option Ast.term).
Variable (sort_of : Ast.Env.context -> Ast.term -> option sort).
Variable (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Lemma template_compare_typed_accepts {Γ t u A B}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (computed : template_compare_typed fuel infer sort_of compare (trans_local Γ) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 unfold template_compare_typed in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - exact (shortcuts _ _ _ _ _ left right syntactic).
 - destruct (infer (trans_local Γ) (trans t)) as [rawA|] eqn:read_left; [|discriminate].
   destruct (readers _ _ _ _ left read_left) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   destruct (sort_of (trans_local Γ) (trans C)) as [s|] eqn:read_sort; [|discriminate].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredC) as [sc sortedC].
   destruct (sorts _ _ _ _ sortedC read_sort) as [Cread].
   destruct (infer (trans_local Γ) (trans u)) as [rawB|] eqn:read_right; [|discriminate].
   destruct (readers _ _ _ _ right read_right) as [[D [erasedD inferredD]]].
   rw -erasedD in computed.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredD) as [sd sortedD].
   destruct (compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans C) (trans D))
     as [same|] eqn:compared_types; [|discriminate].
   destruct same; [|discriminate].
   destruct (types _ _ _ _ _ Cread sortedD compared_types) as [converted_types].
   assert (right_at_C : typing Σ Γ u C).
   { eapply type_Cumul; [exact inferredD|exact Cread|now apply cumul_Sym]. }
   destruct (terms _ _ _ _ _ Cread inferredC right_at_C computed) as [converted].
   exact (sq (conv_retarget (wfΣ := wfΣ) converted left)).
Qed.

Lemma template_compare_with_accepts later {Γ A s t u}
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (sorted : typing Σ Γ A (tSort s))
 (worker : later (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥)
 (computed : template_compare_with fuel later (trans_local Γ) (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 unfold template_compare_with in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - exact (shortcuts _ _ _ _ _ left right syntactic).
 - destruct (Sort.is_sprop s) eqn:irrelevant; [|exact (worker computed)].
   sq. apply cumul_PI; [exact left|exact right|].
   exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity.
Qed.
End PositiveWrappers.

Definition template_compare_argument_spine
 (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ := fix arguments A xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys => match head Γ A with
   | Some ty => match ty with
     | Ast.tProd na dom cod => template_and
         (compare Γ dom (template_relevance_sort na.(binder_relevance)) x y) (fun _ =>
           arguments (Ast.subst0 [x] cod) xs ys)
     | _ => None end
   | None => None end
 | _,_ => Some false
 end.

(** A binder records the relevance of its domain's sort, so the sort the
    comparison of an argument is given decides proof irrelevance as the
    domain's own sort does. *)
Lemma template_relevance_sort_of (s : sort) :
 Sort.is_sprop (template_relevance_sort (relevance_of_sort s)) = Sort.is_sprop s.
Proof. now destruct s. Qed.

Lemma template_binder_relevance_sort {cf : checker_flags} {Σ : global_env_ext} {Γ} {na : aname} {A s}
 (binder : lift_typing typing Σ Γ (j_vass_s na A s)) :
 Sort.is_sprop (template_relevance_sort na.(binder_relevance)) = Sort.is_sprop s.
Proof.
 destruct binder as [_ (s0 & _ & e & relevant)]. cbn in e. subst s0.
 rw -relevant. apply template_relevance_sort_of.
Qed.

Lemma template_is_sprop_relevance (s r : sort) :
 relevance_of_sort s = relevance_of_sort r -> Sort.is_sprop s = Sort.is_sprop r.
Proof. destruct s, r; cbn in *; first [reflexivity|discriminate|idtac]. all: intro same; discriminate same. Qed.

Lemma template_product_sort_relevance (sa sb : sort) :
 Sort.is_sprop (Sort.sort_of_product sa sb) = Sort.is_sprop sb.
Proof. destruct sa, sb; reflexivity. Qed.

(** A product is a proof exactly when its codomain is. *)
Lemma template_product_relevance {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {Γ na sa sb A B s}
 (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s)) : Sort.is_sprop s = Sort.is_sprop sb.
Proof.
 pose proof (parts := inversion_tProd (wfΣ := wfΣ) sorted).
 pose proof (principal := type_Prod Σ Γ na A B sa sb parts.1 parts.2).
 rw -(template_product_sort_relevance sa sb).
 exact (template_is_sprop_relevance _ _ (sort_relevance_unique wfΣ hInj sorted principal)).
Qed.

Section ApplicationArguments.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_argument_retyping {Γ na na' sa sa' sb sb' A A' B B' f a}
 (old : typing Σ Γ f (tProd na sa sb A B)) (argument : typing Σ Γ a A)
 (new : typing Σ Γ f (tProd na' sa' sb' A' B')) : typing Σ Γ a A'.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [s sorted].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) new) as [s' sorted'].
 destruct (reconstructed_type_conversion wfΣ (cumul_Refl typing Σ Γ Conv f _ old) new) as [r products].
 destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ sorted sorted' products)
   as [names [sorts [wf_sorts [codom_sorts [wf_codom [domains codomains]]]]]].
 eapply type_Cumul; [exact argument|exact (cumul_typing wfΣ _ Conv _ _ _ domains).2|exact domains].
Qed.

Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_argument_spine_accepts args : forall Γ f g other T U C,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g other) U ->
 typing Σ Γ f C -> cumulSpec0 typing Σ Γ Conv f g C ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) other) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g other) T ∥.
Proof.
 induction args as [|a args ih]; intros Γ f g other T U C left right inferred agreed computed;
   destruct other as [|b other]; try discriminate computed.
 - exact (sq (conv_retarget (wfΣ := wfΣ) agreed left)).
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact sortedH|exact converted]. }
   pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
     (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in left.
   change (typing Σ Γ (mkApps (mkApp b g) other) U) in right.
   destruct (template_mkApps_components_typed left) as [[F prefix_left] _].
   destruct (template_mkApps_components_typed right) as [[G prefix_right] _].
   pose proof (a_left := annotated_app_argument prefix_left).
   pose proof (b_right := annotated_app_argument prefix_right).
   pose proof (a_new := template_argument_retyping (annotated_app_head prefix_left) a_left new_left).
   pose proof (b_new := template_argument_retyping (annotated_app_head prefix_right) b_right new_right).
   rw -erasedA in computed.
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance))
     (trans a.(aa_arg)) (trans b.(aa_arg))) as [accepted|] eqn:compared; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (terms _ _ _ _ _ _ domain (template_binder_relevance_sort binder) a_new b_new compared)
     as [arguments].
   destruct (template_application_heterogeneous_conversion wfΣ hInj
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
     _ _ prefix_left prefix_right) as [prefix_agreement].
   pose proof (prefix_type := template_application_retyping wfΣ hInj
     (annotated_app_head prefix_left) a_left new_left).
   rw -erasedB -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) (mkApp b g) other T U (subst0 [a.(aa_arg)] B)
     left right prefix_type (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_type) computed).
Qed.
End ApplicationArguments.

Lemma template_neutral_application_next declarations universes n Γ f xs g ys :
 template_compare_neutral declarations universes (S n) Γ (Ast.tApp f xs) (Ast.tApp g ys) =
 if TemplateSyntacticComparison.template_syntax_equal (S n) (Ast.tApp f xs) (Ast.tApp g ys)
 then Some true else
 template_and (template_compare_neutral declarations universes n Γ f g) (fun _ =>
   match template_infer declarations universes n Γ f with
   | Some A => template_compare_argument_spine
       (template_whnf declarations universes n)
       (template_compare_with n (template_compare_worker declarations universes n)) Γ A xs ys
   | None => None end).
Proof. reflexivity. Qed.

Import TemplateConversionSimulations.TemplateConversionReadiness.

Section NeutralApplications.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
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
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_spines_accepts {Γ f g args other T U}
 (left : typing Σ Γ (mkApps f args) T) (right : typing Σ Γ (mkApps g other) U)
 (left_head : isApp f = false) (right_head : isApp g = false)
 (left_nonempty : args <> []) (right_nonempty : other <> [])
 (left_ready : template_head_ready (trans (mkApps f args)))
 (right_ready : template_head_ready (trans (mkApps g other)))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (mkApps f args)) (trans (mkApps g other)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g other) T ∥.
Proof.
 pose proof (left_prefix := template_application_spine_no_prefix wfΣ hInj left_nonempty left).
 pose proof (right_prefix := template_application_spine_no_prefix wfΣ hInj right_nonempty right).
 pose proof (left_erased := template_trans_application_spine f args left_head left_prefix left_nonempty).
 pose proof (right_erased := template_trans_application_spine g other right_head right_prefix right_nonempty).
 rw left_erased right_erased template_neutral_application_next in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
     (Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args))
     (Ast.tApp (trans g) (map (fun a => trans a.(aa_arg)) other))) eqn:shortcut.
 - apply (shortcuts _ _ _ _ _ left right). now rw left_erased right_erased.
 - destruct (template_compare_neutral declarations universes n (trans_local Γ) (trans f) (trans g))
     as [accepted|] eqn:compared_heads; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (infer (trans_local Γ) (trans f)) as [rawC|] eqn:read_head; [|discriminate].
   destruct (template_mkApps_components_typed left) as [[F f_typed] _].
   destruct (template_mkApps_components_typed right) as [[G g_typed] _].
   rw left_erased in left_ready. rw right_erased in right_ready.
   destruct (neutrals _ _ _ _ _ f_typed g_typed (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) compared_heads)
     as [agreed].
   destruct (readers _ _ _ _ f_typed read_head) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   exact (template_compare_argument_spine_accepts wfΣ hInj head compare heads
     (fun Γ A s r t u sorted same lt ut c => terms Γ A s t u sorted lt ut
       (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c)) args
     Γ f g other T U C left right inferredC (conv_retarget (wfΣ := wfΣ) agreed inferredC) computed).
Qed.

Theorem template_neutral_source_applications_accepts {Γ t u T U}
 (left : typing Σ Γ t T) (right : typing Σ Γ u U)
 (left_app : isApp t = true) (right_app : isApp u = true)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans t) (trans u) = Some true) : ∥ cumulSpec0 typing Σ Γ Conv t u T ∥.
Proof.
 destruct (decompose_app t) as [f args] eqn:decomposed.
 destruct (decompose_app u) as [g other] eqn:decomposed'.
 pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
 pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
 pose proof (left_rebuilt := decompose_app_inv decomposed).
 pose proof (right_rebuilt := decompose_app_inv decomposed').
 assert (left_nonempty : args <> []).
 { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
 assert (right_nonempty : other <> []).
 { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
 rw left_rebuilt right_rebuilt in computed, left_ready, right_ready |- *.
 rw left_rebuilt in left. rw right_rebuilt in right.
 exact (template_neutral_spines_accepts left right left_head right_head left_nonempty right_nonempty
   left_ready right_ready computed).
Qed.

Theorem template_neutral_projections_accepts {Γ p q u v pars other s r c d T U}
 (left : typing Σ Γ (tProj p u pars s c) T) (right : typing Σ Γ (tProj q v other r d) U)
 (left_ready : template_head_ready (trans (tProj p u pars s c)))
 (right_ready : template_head_ready (trans (tProj q v other r d)))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tProj p u pars s c)) (trans (tProj q v other r d)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tProj p u pars s c) (tProj q v other r d) T ∥.
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj q (trans d)) then Some true else
   if eqb p q then template_compare_neutral declarations universes n (trans_local Γ) (trans c) (trans d)
   else Some false) = Some true) in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj q (trans d))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (eqb p q) eqn:projections; [|discriminate].
   apply ReflectEq.eqb_eq in projections. subst q.
   destruct (inversion_tProj left) as [md [id [cd [pd [declared [cu [typed_c rest]]]]]]].
   destruct (inversion_tProj right) as [md' [id' [cd' [pd' [declared' [cv [typed_d rest']]]]]]].
   destruct (neutrals _ _ _ _ _ typed_c typed_d left_ready right_ready computed) as [scrutinees].
   exact (template_projection_heterogeneous_conversion wfΣ hInj
     (fun A B atA atB => sq (conv_retarget (wfΣ := wfΣ) scrutinees atA)) _ _ left right).
Qed.
End NeutralApplications.
End TemplateConversionPositive.

(** * [TemplateConversionAgreement] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonSteps.
Module TemplateConversionAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative agreement preserved by successful Template comparisons. *)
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

Import TemplateConversionPositive.

Section ApplicationAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_argument_spine_agrees args : forall Γ f g other T U C answer,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g other) U ->
 typing Σ Γ f C -> cumulSpec0 typing Σ Γ Conv f g C ->
 All2 (fun a b => ∑ X, cumulSpec0 typing Σ Γ Conv a.(aa_arg) b.(aa_arg) X) args other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) other) = Some answer -> answer = true.
Proof.
 induction args as [|a args ih]; intros Γ f g other T U C answer left right inferred agreed pairs computed;
   depelim pairs.
 - injection computed as <-. reflexivity.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sortC sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact sortedH|exact converted]. }
   pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
     (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in left.
   change (typing Σ Γ (mkApps (mkApp y g) l') U) in right.
   destruct (template_mkApps_components_typed left) as [[F prefix_left] _].
   destruct (template_mkApps_components_typed right) as [[G prefix_right] _].
   pose proof (a_left := annotated_app_argument prefix_left).
   pose proof (b_right := annotated_app_argument prefix_right).
   pose proof (a_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_left) a_left new_left).
   pose proof (b_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_right) b_right new_right).
   rw -erasedA in computed.
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance))
     (trans a.(aa_arg)) (trans y.(aa_arg))) as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (arguments_at_A := conv_retarget (wfΣ := wfΣ) arguments a_new).
   pose proof (yes := complete _ _ _ _ _ _ _ domain (template_binder_relevance_sort binder)
     a_new b_new arguments_at_A compared).
   subst accepted.
   destruct (template_application_heterogeneous_conversion wfΣ hInj
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
     _ _ prefix_left prefix_right) as [prefix_agreement].
   pose proof (prefix_type := template_application_retyping wfΣ hInj
     (annotated_app_head prefix_left) a_left new_left).
   rw -erasedB -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) (mkApp y g) l' T U (subst0 [a.(aa_arg)] B) answer
     left right prefix_type (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_type) pairs computed).
Qed.
End ApplicationAgreement.

Import PCUICNormalComparisonSteps.
Import TemplateConversionSimulations.TemplateConversionReadiness.

Section NeutralApplicationAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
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
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis neutral_sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 declarative_neutral_agree Σ Γ t u ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_spines_agree {Γ f g args other T U answer}
 (left : typing Σ Γ (mkApps f args) T) (right : typing Σ Γ (mkApps g other) U)
 (left_head : isApp f = false) (right_head : isApp g = false)
 (left_nonempty : args <> []) (right_nonempty : other <> [])
 (left_ready : template_head_ready (trans (mkApps f args)))
 (right_ready : template_head_ready (trans (mkApps g other)))
 (agreement : declarative_neutral_agree Σ Γ (mkApps f args) (mkApps g other))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (mkApps f args)) (trans (mkApps g other)) = Some answer) : answer = true.
Proof.
 pose proof (left_prefix := template_application_spine_no_prefix wfΣ hInj left_nonempty left).
 pose proof (right_prefix := template_application_spine_no_prefix wfΣ hInj right_nonempty right).
 pose proof (left_erased := template_trans_application_spine f args left_head left_prefix left_nonempty).
 pose proof (right_erased := template_trans_application_spine g other right_head right_prefix right_nonempty).
 pose proof (decomposed := declarative_agreement_decompose_app_rec agreement [] [] All2_nil).
 change (declarative_neutral_agree Σ Γ (decompose_app (mkApps f args)).1
   (decompose_app (mkApps g other)).1 *
   All2 (spine_entry_declarative_agreement Σ Γ) (decompose_app (mkApps f args)).2
     (decompose_app (mkApps g other)).2) in decomposed.
 rw (decompose_app_mkApps f args ltac:(now rw left_head))
   (decompose_app_mkApps g other ltac:(now rw right_head)) in decomposed.
 pose proof (argument_agreements := All2_map_inv
   (observer_declarative_spine_arguments left_head right_head agreement)).
 rw left_erased right_erased template_neutral_application_next in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args))
   (Ast.tApp (trans g) (map (fun a => trans a.(aa_arg)) other))) eqn:shortcut.
 - now injection computed.
 - destruct (template_compare_neutral declarations universes n (trans_local Γ) (trans f) (trans g))
     as [accepted|] eqn:compared_heads; [|discriminate].
   destruct (template_mkApps_components_typed left) as [[F f_typed] _].
   destruct (template_mkApps_components_typed right) as [[G g_typed] _].
   rw left_erased in left_ready. rw right_erased in right_ready.
   pose proof (yes := neutral_complete _ _ _ _ _ _ f_typed g_typed
     (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) decomposed.1 compared_heads).
   subst accepted.
   destruct (infer (trans_local Γ) (trans f)) as [rawC|] eqn:read_head; [|discriminate].
   destruct (neutral_sound _ _ _ _ _ f_typed g_typed
     (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) compared_heads) as [agreed].
   destruct (readers _ _ _ _ f_typed read_head) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   exact (template_compare_argument_spine_agrees wfΣ hInj head compare heads
     (fun Γ A s r t u answer sorted same lt ut cv c => complete Γ A s t u answer sorted lt ut cv
       (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c)) args
     Γ f g other T U C answer left right inferredC (conv_retarget (wfΣ := wfΣ) agreed inferredC)
     argument_agreements computed).
Qed.


Theorem template_neutral_source_applications_agree {Γ t u T U answer}
 (left : typing Σ Γ t T) (right : typing Σ Γ u U)
 (left_app : isApp t = true) (right_app : isApp u = true)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : declarative_neutral_agree Σ Γ t u)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (decompose_app t) as [f args] eqn:decomposed.
 destruct (decompose_app u) as [g other] eqn:decomposed'.
 pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
 pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
 pose proof (left_rebuilt := decompose_app_inv decomposed).
 pose proof (right_rebuilt := decompose_app_inv decomposed').
 assert (left_nonempty : args <> []).
 { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
 assert (right_nonempty : other <> []).
 { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
 rw left_rebuilt right_rebuilt in computed, left_ready, right_ready, agreement.
 rw left_rebuilt in left. rw right_rebuilt in right.
 exact (template_neutral_spines_agree left right left_head right_head left_nonempty right_nonempty
   left_ready right_ready agreement computed).
Qed.

Theorem template_neutral_projections_agree {Γ p q u v pars other s r c d T U answer}
 (left : typing Σ Γ (tProj p u pars s c) T) (right : typing Σ Γ (tProj q v other r d) U)
 (left_ready : template_head_ready (trans (tProj p u pars s c)))
 (right_ready : template_head_ready (trans (tProj q v other r d)))
 (agreement : declarative_neutral_agree Σ Γ (tProj p u pars s c) (tProj q v other r d))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tProj p u pars s c)) (trans (tProj q v other r d)) = Some answer) : answer = true.
Proof.
 depelim agreement.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj p (trans d)) then Some true else
   if eqb p p then template_compare_neutral declarations universes n (trans_local Γ) (trans c) (trans d)
   else Some false) = Some answer) in computed.
 rw ReflectEq.eqb_refl in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj p (trans d))) eqn:shortcut.
 - now injection computed.
 - destruct (inversion_tProj left) as [md [id [cd [pd [declared [cu [typed_c rest]]]]]]].
   destruct (inversion_tProj right) as [md' [id' [cd' [pd' [declared' [cv [typed_d rest']]]]]]].
   eapply (neutral_complete _ _ _ _ _ _ typed_c typed_d left_ready right_ready); eassumption.
Qed.
End NeutralApplicationAgreement.

Section TypedAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable fuel : nat.
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis types : forall Γ A B sa sb answer,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 cumulSpec0 typing Σ Γ Conv A B (tSort sa) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis terms : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_typed_agrees {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_typed fuel infer sort_of compare (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 unfold template_compare_typed in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - now injection computed.
 - destruct (infer (trans_local Γ) (trans t)) as [rawA|] eqn:read_left; [|discriminate].
   destruct (readers _ _ _ _ left read_left) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   destruct (sort_of (trans_local Γ) (trans C)) as [s|] eqn:read_sort; [|discriminate].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredC) as [sc sortedC].
   destruct (sorts _ _ _ _ sortedC read_sort) as [Cread].
   destruct (infer (trans_local Γ) (trans u)) as [rawB|] eqn:read_right; [|discriminate].
   destruct (readers _ _ _ _ right read_right) as [[D [erasedD inferredD]]].
   rw -erasedD in computed.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredD) as [sd sortedD].
   pose proof (converted_at_C := conv_retarget (wfΣ := wfΣ) converted inferredC).
   pose proof (right_at_C := (cumul_typing wfΣ _ Conv _ _ _ converted_at_C).2).
   pose proof (converted_types := ComputationalSoundness.typing_types_comparison wfΣ right_at_C inferredD Cread).
   destruct (compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans C) (trans D))
     as [same|] eqn:compared_types; [|discriminate].
   pose proof (yes := types _ _ _ _ _ _ Cread sortedD converted_types compared_types). subst same.
   exact (terms _ _ _ _ _ _ Cread inferredC right_at_C converted_at_C computed).
Qed.
End TypedAgreement.
End TemplateConversionAgreement.

(** * [TemplateConversionCaseTelescope] *)
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
Module TemplateConversionCaseTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The Template walk of an inductive node's arguments along the declared
    telescope, related to [cumul_ctx_inst] in both directions. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICGlobalEnv.
Import PCUICSubstCongr.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionPositive PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_inductive_telescope_trans kn md id rawmd rawid inst
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  template_inductive_telescope inst rawmd rawid = trans_local (List.rev (ind_telescope md id inst)).
Proof.
  unfold template_inductive_telescope, ind_telescope, trans_local.
  rw (template_translated_parameters _ _ _ block) (template_translated_indices _ _ _ _ _ _ body).
  rw map_rev. f_equal. change (map trans_decl ?x) with (trans_local x).
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.

Section TelescopeWalk.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.

Local Abbreviation walk Γ s tel args args' :=
  (template_compare_telescope (compare (trans_local Γ)) (map trans s) (trans_local tel)
    (map trans args) (map trans args')).

Lemma prefix_head_relevance {Γ Δ tel} {na : aname} {sd T}
  (h : wf_local Σ (Γ ,,, Δ ,,, List.rev (vass na sd T :: tel))) :
  Sort.is_sprop (template_relevance_sort na.(binder_relevance)) = Sort.is_sprop sd.
Proof.
  cbn in h. rw /app_context -app_assoc in h.
  change (wf_local Σ (((Γ ,,, Δ) ,, vass na sd T) ,,, List.rev tel)) in h.
  exact (template_binder_relevance_sort (All_local_env_tip (All_local_env_app_inv h).1).2).
Qed.

Lemma template_compare_telescope_step Γ s na sd T tel x xs y ys :
  walk Γ s (vass na sd T :: tel) (x :: xs) (y :: ys) =
  template_and (compare (trans_local Γ) (trans (subst s 0 T))
      (template_relevance_sort na.(binder_relevance)) (trans x) (trans y))
    (fun _ => walk Γ (x :: s) tel xs ys).
Proof. cbn. now rw trans_subst. Qed.

Lemma template_compare_telescope_let Γ s na sd body T tel xs ys :
  walk Γ s (vdef na sd body T :: tel) xs ys = walk Γ (subst0 s body :: s) tel xs ys.
Proof. cbn. now rw trans_subst. Qed.

Section Sound.
Hypothesis terms : forall Γ A s r t u,
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
  compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Lemma template_compare_prefix_sound Γ tel : forall Δ s s' args args',
  ∥ conv_subslet2 (Σ := Σ) Γ s s' Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args (subst_telescope s 0 tel) ∥ ->
  ∥ ctx_inst (typing Σ) Γ args' (subst_telescope s' 0 tel) ∥ ->
  walk Γ s tel args args' = Some true ->
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (subst_telescope s 0 tel) ∥.
Proof.
  induction tel as [|decl tel ih]; intros Δ s s' args args' hsub hwf hleft hright computed.
  - exact (cumul_ctx_inst_done hleft hright).
  - pose proof (hleftc := ctx_inst_cons_move hleft).
    pose proof (hrightc := ctx_inst_cons_move hright).
    destruct decl as [na [body|] T sd].
    + rw template_compare_telescope_let in computed.
      pose proof (rest := ih (Δ ,, vdef na sd body T) (subst0 s body :: s) (subst0 s' body :: s') args args'
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        (ctx_inst_prefix_move (ctx_inst_def_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_def_tail hrightc)) computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_def _ _ na sd (subst s 0 body) (subst s 0 T) _ _ _ r)).
    + destruct args as [|a args].
      { exfalso. destruct hleftc as [missing]. depelim missing. }
      destruct args' as [|a' args'].
      { exfalso. destruct hrightc as [missing]. depelim missing. }
      rw template_compare_telescope_step in computed.
      destruct (compare _ _ _ _ _) as [[]|] eqn:head_test; try discriminate computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      pose proof (ha := ctx_inst_ass_head hleftc).
      pose proof (ha' := prefix_right_head (sq wfΣ) hsub hT (ctx_inst_ass_head hrightc)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted].
      destruct ha as [ha0], ha' as [ha'0].
      destruct (terms _ _ _ _ _ _ sorted (prefix_head_relevance hw) ha0 ha'0 head_test) as [conv].
      pose proof (rest := ih (Δ ,, vass na sd T) (a :: s) (a' :: s') args args'
        (prefix_extend hsub (sq ha0) (ctx_inst_ass_head hrightc) (sq conv)) (prefix_tail_wf (sq hw))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hleftc))
        (ctx_inst_prefix_move (ctx_inst_ass_tail hrightc)) computed).
      apply cumul_ctx_inst_cons_move.
      destruct (cumul_ctx_inst_prefix_move rest) as [r].
      exact (sq (cumul_ctx_inst_ass _ _ na sd (subst s 0 T) a a' _ _ _ (conv, (ha0, ha'0)) r)).
Qed.

Theorem template_compare_telescope_sound Γ tel args args'
  (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
  (hleft : ∥ ctx_inst (typing Σ) Γ args tel ∥)
  (hright : ∥ ctx_inst (typing Σ) Γ args' tel ∥)
  (computed : template_compare_telescope (compare (trans_local Γ)) [] (trans_local tel)
    (map trans args) (map trans args') = Some true) :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥.
Proof.
  apply cumul_ctx_inst_empty_move.
  exact (template_compare_prefix_sound Γ tel [] [] [] args args' conv_subslet2_empty hwf
    (ctx_inst_empty_move hleft) (ctx_inst_empty_move hright) computed).
Qed.
End Sound.

Section Complete.
Hypothesis complete : forall Γ A s r t u answer,
  typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
  cumulSpec0 typing Σ Γ Conv t u A ->
  compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.

Lemma template_compare_prefix_complete Γ tel : forall Δ s args args' answer,
  ∥ conv_subslet2 (Σ := Σ) Γ s s Δ Δ ∥ ->
  ∥ wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ∥ ->
  cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ args args'
    (subst_telescope s 0 tel) ->
  walk Γ s tel args args' = Some answer -> answer = true.
Proof.
  induction tel as [|decl tel ih]; intros Δ s args args' answer hsub hwf related computed.
  - depelim related. cbn in computed. now injection computed.
  - rw subst_telescope_cons in related.
    destruct decl as [na [body|] T sd]; cbn in related.
    + rw template_compare_telescope_let in computed.
      depelim related.
      pose proof (e := subst_app_telescope [subst s 0 body] s 0 tel). cbn in e.
      rw -e in related.
      exact (ih (Δ ,, vdef na sd body T) (subst0 s body :: s) args args' answer
        (prefix_extend_def (sq wfΣ) hsub (prefix_head_let hwf)) (prefix_tail_wf hwf)
        related computed).
    + depelim related.
      pose proof (e := subst_app_telescope [i] s 0 tel). cbn in e.
      rw -e in related.
      rw template_compare_telescope_step in computed.
      destruct hwf as [hw].
      pose proof (hT := prefix_head_sorted (sq hw)).
      destruct (prefix_left_sorting (sq wfΣ) hsub hT) as [sorted].
      pose proof (typed := cumul_typing wfΣ _ Conv _ _ _ c).
      destruct (compare _ _ _ _ _) as [same|] eqn:head_test; [|discriminate computed].
      pose proof (yes := complete _ _ _ _ _ _ _ sorted (prefix_head_relevance hw) typed.1 typed.2 c head_test).
      subst same.
      exact (ih (Δ ,, vass na sd T) (i :: s) inst inst' answer
        (prefix_extend hsub (sq typed.1) (sq typed.1) (sq (cumul_Refl typing Σ Γ Conv _ _ typed.1)))
        (prefix_tail_wf (sq hw)) related computed).
Qed.

Theorem template_compare_telescope_complete Γ tel args args' answer
  (hwf : ∥ wf_local Σ (Γ ,,, List.rev tel) ∥)
  (related : cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ args args' tel)
  (computed : template_compare_telescope (compare (trans_local Γ)) [] (trans_local tel)
    (map trans args) (map trans args') = Some answer) :
  answer = true.
Proof.
  rw -(subst_telescope_empty 0 tel) in related.
  exact (template_compare_prefix_complete Γ tel [] [] args args' answer conv_subslet2_empty hwf
    related computed).
Qed.
End Complete.
End TelescopeWalk.
End TemplateConversionCaseTelescope.

(** * [TemplateConversionCasePositive] *)
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
Module TemplateConversionCasePositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for neutral case comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICUnivSubstitutionConv PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete TemplateConversionPositive TemplateConversionCaseTelescope.


Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
Import PCUICContextConversionTyp.


Definition template_compare_case_branches
 (compare : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,_) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and (compare (fields ++ Γ) x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.

Lemma template_branch_application_fields ci md id p cd k names fields result
 (computed : template_branch_application ci md id p cd k names = Some (fields,result)) :
 template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd p.(Ast.pparams) names = Some fields.
Proof.
 unfold template_branch_application in computed.
 destruct (template_fields_context _ _ _ _ _ _) as [actual|] eqn:read; [|discriminate].
 destruct (template_parameter_values _ _ _) as [values|]; [|discriminate].
 destruct (template_motive _ _ _ _) as [ty|]; [|discriminate].
 injection computed as <- <-. reflexivity.
Qed.

Definition template_compare_case_branches_at
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,result) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and
           (compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
             x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Definition template_compare_case_step declarations universes
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (compare_typed : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci p c brs ci' p' c' brs' : option bool :=
 if eqb ci ci' then
   let* (md,id) := template_inductive declarations ci.(ci_ind) in
   match p.(Ast.pinvert),p'.(Ast.pinvert) with
   | Some indices,Some indices' =>
     universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) &&?
     template_compare_telescope (compare Γ) []
       (template_inductive_telescope p.(Ast.puinst) md id)
       (p.(Ast.pparams) ++ indices) (p'.(Ast.pparams) ++ indices') &&?
     compare Γ (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(Ast.puinst)) (p.(Ast.pparams) ++ indices))
       (subst_instance p.(Ast.puinst) id.(Ast.Env.ind_sort)) c c' &&?
     (let* predctx := template_predicate_context ci md id p in
      template_compare_types compare (predctx ++ Γ) p.(Ast.preturn) p'.(Ast.preturn) &&?
      template_compare_case_branches_at compare Γ ci md id p 0 brs brs')
   | _,_ =>
     universes.(template_instance_compare) p.(Ast.puinst) p'.(Ast.puinst) &&?
     template_compare_list (compare_typed Γ) p.(Ast.pparams) p'.(Ast.pparams) &&?
     compare_typed Γ c c' &&?
     (let* predctx := template_predicate_context ci md id p in
      compare_typed (predctx ++ Γ) p.(Ast.preturn) p'.(Ast.preturn) &&?
      template_compare_case_branches compare_typed Γ ci md id p 0 brs brs')
   end
 else Some false.

Lemma template_neutral_case_next declarations universes n Γ ci p c brs ci' p' c' brs' :
 template_compare_neutral declarations universes (S n) Γ
   (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') =
 if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') then Some true else
 template_compare_case_step declarations universes
   (template_compare_with n (template_compare_worker declarations universes n))
   (template_compare_typed n (template_infer declarations universes n) (template_sort declarations universes n)
     (template_compare_with n (template_compare_worker declarations universes n)))
   Γ ci p c brs ci' p' c' brs'.
Proof. reflexivity. Qed.

Section CaseTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_translated_sort kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_sort) = id.(ind_sort).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Lemma template_case_motive_term {Γ ci p md id rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_motive ci rawmd rawid (template_erased_predicate p) =
 Some (trans (case_motive (case_predicate_context ci.(ci_ind) md id p) p)).
Proof.
 unfold template_motive.
 rw (template_predicate_context_source wfΣ declared side block body) /=.
 unfold case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** A branch's type, computed as the typing rule states it. *)
Lemma template_case_branch_application {Γ ci p md id k cd br rawmd rawid}
 (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) :
 template_branch_application ci rawmd rawid (template_erased_predicate p)
   (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
   k (map decl_name br.(bcontext)) =
 Some (trans_local (inst_case_branch_context p br),
   trans (case_branch_type ci.(ci_ind) md id p br
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2).
Proof.
 pose proof (parameters := template_case_parameters wfΣ (proj1 declared) side).
 pose proof side as side0.
 destruct side0 as [_ _ consistent _ cache _ _ _ _ _ _ _].
 pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br k
   _ block consistent parameters shape (template_case_motive_term (proj1 declared) side block body)).
 cbn zeta in computed. rw computed. do 2 f_equal.
 rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ declared cache)|].
 now rw trans_lift.
Qed.

Lemma template_case_branch_relevance {Γ ci p md id}
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p)) :
 Sort.is_sprop (template_relevance_sort ci.(ci_relevance)) = Sort.is_sprop p.(psort).
Proof.
 destruct side as [_ _ _ _ _ _ elim _ _ _ _ _].
 rw -elim. apply template_relevance_sort_of.
Qed.
End CaseTypes.

Section NeutralCaseAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_case_branches_at_accepts {Γ ci md id p p' c c' brs brs' T U rawmd rawid}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci p' c' brs') U)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
 (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
   (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (returns : cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) Conv
   p.(preturn) p'.(preturn) (tSort p.(psort)))
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (computed : template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some true) :
 ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
   Γ p brs brs' typs ∥.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 destruct (case_branches_judgements (sq branches')) as [judges'].
 pose proof (relevant := template_case_branch_relevance side).
 assert (walk : forall k ctors bs bs',
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k ctors bs ->
   All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) k ctors bs' ->
   template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     k (map template_erased_branch bs) (map template_erased_branch bs') = Some true ->
   ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
     Γ p bs bs' typs ∥).
 { intros k ctors bs bs' jl.
   induction jl as [|k cd br ctors bs judge tail ih] in bs' |- *; intros jr checked.
   - depelim jr. apply sq. exists []. constructor.
   - depelim jr. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches_at] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     change (map decl_name (bcontext br)) with (Ast.bcontext (template_erased_branch br)) in checked.
     rw (template_case_branch_application wfΣ hd side block body jleft.1) in checked.
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare _ _ _ (trans br.(bbody)) (trans y.(bbody))) as [accepted|] eqn:compared; [|discriminate].
     destruct accepted; [|discriminate].
     rw (template_compare_relevance_only declarations universes n _ _ _ _ _ _ relevant) in compared.
     assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
     rw -context_trans in compared.
     assert (left_context : (case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1 = inst_case_branch_context p br).
     { change (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd = inst_case_branch_context p br).
       exact (case_branch_context_eq jleft.1). }
     rw -left_context in compared.
     destruct (branch_body_moved_dep (sq wfΣ) (sq hInj) instances sorts (sq hd) (sq left) (sq right)
       (sq arguments) (sq returns) (sq jleft) (sq b) (sq b.2.2.1)) as [moved].
     destruct (terms _ _ _ _ _ jleft.2.2.2 jleft.2.2.1 moved compared) as [converted].
     destruct (branch_comparison_alpha (sq converted) (sq jleft.1) (sq b.1)) as [entry].
     destruct (ih _ jr checked) as [[typs rest]].
     apply sq. exists ((case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 :: typs).
     constructor; assumption. }
 exact (walk _ _ _ _ judges judges' computed).
Qed.

Theorem template_neutral_cases_accepts {Γ ci ci' p p' c c' brs brs' T U}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (right : typing Σ Γ (tCase ci' p' c' brs') U)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci' p' c' brs') T ∥.
Proof.
 change (template_compare_neutral declarations universes (S n) (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci' (template_erased_predicate p') (trans c') (map template_erased_branch brs')) = Some true) in computed.
 rw template_neutral_case_next in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci' (template_erased_predicate p') (trans c') (map template_erased_branch brs'))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - unfold template_compare_case_step in computed.
   destruct (eqb ci ci') eqn:info; [|discriminate].
   apply ReflectEq.eqb_eq in info. subst ci'.
   destruct (inversion_tCase (wfΣ := wfΣ) left) as [md [id [indices [ps [declared rest]]]]].
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   rw lookup in computed.
   change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in computed.
   change (Ast.pinvert (template_erased_predicate p')) with (Some (map trans p'.(pindices))) in computed.
   cbn iota beta in computed.
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)) in computed.
   change (Ast.pparams (template_erased_predicate p')) with (map trans p'.(pparams)) in computed.
   destruct (universes.(template_instance_compare) p.(puinst) p'.(puinst)) as [inst|] eqn:instances; [|discriminate].
   destruct inst; [|discriminate].
   assert (same_instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst)).
   { rw template_constraint_instance_eqb in instances. injection instances as same.
     now apply normal_instance_eqb_spec. }
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
   pose proof side as side0. destruct side0 as [_ _ cu _ _ _ _ ind_inst _ _ _ _].
   pose proof side' as side1. destruct side1 as [_ _ cu' _ _ _ _ ind_inst' _ _ _ _].
   pose proof (wfΓ := typing_wf_local left).
   rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) -!map_app in computed.
   destruct (template_compare_telescope _ _ _ _ _) as [walked|] eqn:walk_test; [|discriminate].
   destruct walked; [|discriminate].
   assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   assert (node_right : typing Σ Γ (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
     (tSort (subst_instance p'.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   assert (telescope_wf : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id p.(puinst))))).
   { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu).1. }
   pose proof (right_arguments := ind_right_arguments (sq wfΣ) eq_refl declared same_instances
     (sq node_left) (sq node_right)).
   destruct (template_compare_telescope_sound wfΣ compare
     (fun Γ A s r t u sorted same l r' c => terms Γ A s t u sorted l r'
       (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c)) Γ _ _ _ (sq telescope_wf) (sq ind_inst) right_arguments walk_test) as [typed_arguments].
   destruct (compare _ _ _ (trans c) (trans c')) as [scrutinee|] eqn:scrutinees; [|discriminate].
   destruct scrutinee; [|discriminate].
   rw (template_translated_sort _ _ _ _ _ _ body) in scrutinees.
   change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (p.(pparams) ++ p.(pindices))))
     with (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) in scrutinees.
   assert (nodes : cumulSpec0 typing Σ Γ Conv (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))).
   { eapply cumul_Ind; [exact wfΓ|exact declared|exact cu|exact cu'|exact same_instances|].
     exact (cumul_ctx_inst_impl typed_arguments (fun _ _ _ c => c.1)). }
   assert (right_scrutinee : typing Σ Γ c' (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))).
   { eapply type_Cumul; [exact hc'|exact node_left|]. now apply cumul_Sym. }
   destruct (terms _ _ _ _ _ node_left hc right_scrutinee scrutinees) as [converted_scrutinees].
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   destruct (template_compare_types _ _ (trans p.(preturn)) (trans p'.(preturn))) as [returned|] eqn:returns; [|discriminate].
   destruct returned; [|discriminate].
   rw (template_compare_types_at_sort declarations universes n _ p.(psort)) in returns.
   destruct (case_predicate_ctx_conv (sq wfΣ) same_instances declared
     (sq left) (sq right) (sq typed_arguments)) as [contexts].
   pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
     contexts (typing_wf_local hret) hret').
   destruct (types _ _ _ _ _ hret right_return returns) as [converted_returns].
   pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
     (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
   pose proof (converted_branches := template_case_branches_at_accepts
     left right same_instances sorts typed_arguments converted_returns declared block body computed).
   exact (case_frame_conversion (sq wfΣ) same_instances sorts declared (sq left) (sq right)
     (sq typed_arguments) (sq converted_scrutinees) (sq converted_returns) converted_branches).
Qed.
End NeutralCaseAcceptance.
End TemplateConversionCasePositive.

(** * [TemplateConversionSingleton] *)
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICAnnotatedBeta PCUICClosed.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionSingleton.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Singleton guard and reduct simulation for direct Template conversion. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec PCUICEquality PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICLiftSubst PCUICSigmaCalculus PCUICCtxInst PCUICClosedTyp.
Import PCUICRenameTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICComputationalNormalCertification PCUICComputationalNormalSound PCUICNormalSound PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionComparison TemplateMetadataCompleteness TemplateSyntaxEquality PCUICConversionCongruence TemplateConversionCasePositive.
Import PCUICAnnotatedBeta PCUICAnnotatedSpine PCUICGlobalEnv PCUICCaseInstantiation PCUICClosed PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICContextSubst PCUICCtxInst PCUICCases.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.

Lemma template_constructor_proof_fields kn count npars inst cd :
  template_constructor_fields_are_proofs (trans_constructor_body kn count npars inst cd) =
  constructor_fields_are_proofs cd.
Proof.
  unfold template_constructor_fields_are_proofs, trans_constructor_body,
    abstract_block_context, constructor_fields_are_proofs. cbn.
  rw /trans_local mapi_map.
  transitivity (forallb template_field_is_proof
    (mapi (fun _ d => trans_decl d) cd.(cstr_args))).
  - apply All_Forall.forallb_mapi. intros k [na [b|] A s] selected; reflexivity.
  - rw mapi_cst_map forallb_map.
    apply forallb_ext. intros [na [b|] A s]; reflexivity.
Qed.

Lemma template_constructor_field_names kn count npars inst cd :
  map TemplateBasicAst.decl_name
    (trans_constructor_body kn count npars inst cd).(Ast.Env.cstr_args) = map decl_name cd.(cstr_args).
Proof.
  unfold trans_constructor_body, abstract_block_context. cbn.
  rw map_mapi /trans_local mapi_map.
  transitivity (mapi (fun _ d => decl_name d) cd.(cstr_args)).
  - apply mapi_ext. intros i [na body A sd]. reflexivity.
  - apply mapi_cst_map.
Qed.

Lemma template_branch_field_names ind md cd :
  map decl_name (cstr_branch_context ind md cd) = map decl_name cd.(cstr_args).
Proof.
  change (forget_types (cstr_branch_context ind md cd) = forget_types cd.(cstr_args)).
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  now rw !forget_types_fold_context_k.
Qed.

Section SourceData.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ ci p c brs}
  (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_branch_context : Δ = inst_case_branch_context p d.(D.ic_branch).
Proof.
  unfold Δ, D.case_branch_result. rw case_branch_type_fst.
  exact (case_branch_context_eq d.(D.ic_branch_context)).
Qed.

Lemma template_singleton_context_trans :
  trans_local (D.ic_context d) = trans_local Δ ++ trans_local Γ.
Proof. unfold D.ic_context, trans_local, app_context. apply map_app. Qed.

Lemma template_singleton_reduct_trans :
  let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl) in
  {values : list term &
    (template_context_values (trans_local Δ)
      (List.rev (template_make_projections ci (template_erased_predicate p) (trans c)
        (map TemplateBasicAst.decl_name rawcd.(Ast.Env.cstr_args)) #|trans_local Δ| (trans_local Δ))) =
      Some (map trans values)) *
    (Ast.subst0 (map trans values) (trans d.(D.ic_branch).(bbody)) = trans (D.ic_reduct d))}.
Proof.
  intro rawcd. unfold rawcd. rw template_constructor_field_names -(template_branch_field_names ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)).
  rw trans_local_length template_make_projections_trans -map_rev.
  assert (arity : #|List.rev (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
      c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
      (cstr_branch_context ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)) Δ Δ)| =
    (0 + context_assumptions d.(D.ic_branch).(bcontext))%nat).
  { rw List.length_rev make_projections_length template_singleton_branch_context.
    unfold inst_case_branch_context. now rw inst_case_context_assumptions. }
  destruct (template_iota_substitution 0 p d.(D.ic_branch) _ arity) as [values [computed reduct]].
  exists values. split.
  - rw -template_singleton_branch_context in computed. exact computed.
  - exact reduct.
Qed.
End SourceData.

Section GuardSimulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

(** The runtime computes the motive as a function, as the source rule states
    it. *)
Lemma template_singleton_motive_term {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive ci rawmd rawid (template_erased_predicate p) =
  Some (trans (D.case_predicate_term ci d.(D.ic_mdecl) d.(D.ic_idecl) p)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive.
  rw (template_predicate_context_source wfΣ d.(D.ic_declared) side block body) /=.
  unfold D.case_predicate_term, case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** The runtime computes the branch's declared type exactly as the source
    rule states it, so the right side of the guard is the type the
    certificate's premise describes. *)
Lemma template_singleton_branch_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans (D.ic_right d)).
Proof.
  set (md := d.(D.ic_mdecl)) in *. set (id := d.(D.ic_idecl)) in *. set (cd := d.(D.ic_cdecl)) in *.
  set (br := d.(D.ic_branch)) in *.
  pose proof (declared := d.(D.ic_declared)).
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    declared d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (parameters := template_case_parameters wfΣ declared side).
  assert (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd).
  { split; [exact declared|]. unfold id, cd. now rw d.(D.ic_one_constructor). }
  pose proof side as side0.
  destruct side0 as [eq_npars wf_pred consistent wf_pctx cache _ _ _ _ _ _ _].
  pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br 0
    _ block consistent parameters d.(D.ic_branch_context) (template_singleton_motive_term typed block body)).
  cbn zeta in computed.
  rw -(template_singleton_branch_context d) in computed.
  rw computed. do 2 f_equal.
  unfold D.ic_right, D.case_branch_result, D.case_predicate_term.
  rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ hd cache)|].
  now rw trans_lift.
Qed.

Theorem template_singleton_branch_type {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
        #|d.(D.ic_mdecl).(ind_params)|
        (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
      0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) R (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (D.ic_right d). split; [exact (template_singleton_branch_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.2.
Qed.

(** The guard compares the motive at the scrutinee's indices with the
    branch's declared type, up to the conversions the two sides carry. *)
Theorem template_singleton_guard_correct {T L B answer}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B answer) :
  template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) answer.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (closed := wf_local_closed_context (wfΣ := wfΣ) data.2.2.2.1).
  unfold template_verdict in *. split.
  - intro accepted. destruct ((proj1 compared) accepted) as [converted]. apply sq.
    eapply cumul_Trans; [exact closed|exact left|].
    eapply cumul_Trans; [exact closed|exact converted|]. now apply cumul_Sym.
  - intros [guard]. apply (proj2 compared). apply sq.
    eapply cumul_Trans; [exact closed|apply cumul_Sym; exact left|].
    eapply cumul_Trans; [exact closed|exact guard|exact right].
Qed.

Corollary template_singleton_accepted_sound {T L B}
  (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
  ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥.
Proof.
  destruct ((proj1 (template_singleton_guard_correct typed left right compared)) eq_refl) as [guard].
  apply sq. exact (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ
    d fields guard typed).
Qed.

(** The left side of the guard is the source result type itself, so after
    lifting it is [D.ic_left d]. *)
Lemma template_singleton_motive_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) =
  Some (trans (D.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive_application. rw (template_singleton_motive_term typed block body) /=.
  unfold D.case_result_type, case_type.
  rw trans_mkApps_app_spine.
  - pose proof (walk := case_predicate_ctx_inst (wfΣ := wfΣ) (typing_wf_local scrutinee)
      d.(D.ic_declared) side scrutinee).
    pose proof (bound := ctx_inst_length walk). now rw context_assumptions_rev in bound.
  - now rw map_app.
Qed.

Theorem template_singleton_motive {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) = Some (trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (lift0 #|Δ| R) (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (D.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c).
  split; [exact (template_singleton_motive_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.1.
Qed.

End GuardSimulation.

Section SingletonComputation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (universes : template_universe_comparison)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (D.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_permission rawid
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  rawid.(Ast.Env.ind_kelim) = IntoAny.
Proof.
  pose proof (allowed := d.(D.ic_elimination) Sort.type0).
  rw (template_translated_elimination _ _ _ _ _ _ body) in allowed.
  destruct rawid.(Ast.Env.ind_kelim); try reflexivity; discriminate allowed.
Qed.

(** The equation includes both guard outcomes and the syntactic fixed point.
    The motive is instantiated at the indices the match stores, so the
    scrutinee is never read: only the type comparison is recursive. *)
Theorem template_case_step_singleton reduce sort_of compare
  {rawmd rawid R B guard}
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_application ci rawmd rawid (template_erased_predicate p)
    (map trans p.(pindices)) (trans c) = Some (trans R))
  (branch : template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans B))
  (compared : template_compare_types compare (trans_local (D.ic_context d))
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) :
  template_case_step declarations universes reduce sort_of compare (trans_local Γ)
    ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
  if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
    if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
    then Some (trans (tCase ci p c brs)) else reduce (trans_local Γ) (trans (D.ic_reduct d))
  else Some (trans (tCase ci p c brs)).
Proof.
  pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
  unfold template_case_step.
  rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) d.(D.ic_relevance).
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) d.(D.ic_one_constructor)
    raw_branches (template_singleton_permission rawid body).
  cbn [map].
  rw template_constructor_proof_fields.
  try change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))).
  rw motive.
  cbn [template_erased_branch]. rw branch /=.
  rw -(template_singleton_context_trans d) trans_local_length -trans_lift compared /=.
  destruct (template_singleton_reduct_trans d) as [values [computed reduct]].
  rw trans_local_length in computed.
  rw computed /= reduct. reflexivity.
Qed.

(** Rejection and the syntactic fixed point require no bound for reducing
    the reduct. *)
Theorem template_singleton_dispatch_eventually {rawmd rawid R B read_sort guard} result
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_application ci rawmd rawid (template_erased_predicate p)
    (map trans p.(pindices)) (trans c) = Some (trans R))
  (branch : template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans B)) :
  eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
    (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) ->
  (constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = false ->
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (D.ic_reduct d)) = Some result)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs))).
Proof.
  intros compared continuation.
  assert (after : eventually (fun fuel =>
    (if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs))
      else template_whnf declarations universes fuel (trans_local Γ) (trans (D.ic_reduct d))
     else Some (trans (tCase ci p c brs))) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs)))).
  { destruct (constructor_fields_are_proofs d.(D.ic_cdecl)); cbn in *; [|exists 0; reflexivity].
    destruct guard.
    - destruct (eqb_template_term _ _) eqn:fixed_point.
      + exists 0. reflexivity.
      + exact (continuation eq_refl eq_refl).
    - exists 0. reflexivity. }
  destruct (eventually_pair _ _ compared after) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [compared' after'].
  rw -(template_compare_types_at_sort declarations universes fuel _ read_sort) in compared'.
  change (template_whnf declarations universes (S fuel) (trans_local Γ)
    (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
      if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
      then Some (trans (tCase ci p c brs)) else Some result
    else Some (trans (tCase ci p c brs))).
  rw template_whnf_case_next.
  rw (template_case_step_singleton _ _ _ body lookup motive branch compared').
  exact after'.
Qed.

(** A successful guard transfers the reduct's bound even when the
    erased reduct is syntactically identical to the source. *)
Theorem template_singleton_eventually {rawmd rawid R B read_sort guard} result
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid))
  (motive : template_motive_application ci rawmd rawid (template_erased_predicate p)
    (map trans p.(pindices)) (trans c) = Some (trans R))
  (branch : template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans B)) :
  eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
    (trans_local (D.ic_context d)) (Ast.tSort read_sort) (Sort.super read_sort)
    (trans (lift0 #|Δ| R)) (trans B) = Some guard) ->
  (constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true ->
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (D.ic_reduct d)) = Some result)) ->
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (tCase ci p c brs)) =
    if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs))).
Proof.
 intros compared continuation.
 pose proof (dispatched := template_singleton_dispatch_eventually result body lookup motive
   branch compared (fun accepted _ => continuation accepted)).
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl)); cbn [andb] in *; [|exact dispatched].
 destruct guard; [|exact dispatched].
 destruct (eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))) eqn:fixed.
 - assert (same : trans (D.ic_reduct d) = trans (tCase ci p c brs)).
   { change (eqb (trans (D.ic_reduct d)) (trans (tCase ci p c brs)) = true) in fixed.
     now apply ReflectEq.eqb_eq in fixed. }
   change (eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans (tCase ci p c brs)) = Some result)).
   rw -same. exact (continuation eq_refl).
 - exact dispatched.
Qed.

(** A single local simulation rule derives the computed motive witness and
    combines the semantic guard, evaluator equation and accepted reduction.
    The smaller comparator call is the induction hypothesis. *)
Theorem template_singleton_simulation {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid)
  (lookup : template_inductive declarations ci.(ci_ind) = Some (rawmd, rawid)) :
  {R : term & {B : term & forall reduce sort_of compare guard,
    template_compare_types compare (trans_local (D.ic_context d))
      (trans (lift0 #|Δ| R)) (trans B) = Some guard ->
    template_verdict Σ (D.ic_context d) (tSort p.(psort)) (lift0 #|Δ| R) B guard ->
    template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) guard /\
    (template_case_step declarations universes reduce sort_of compare (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (map template_erased_branch brs) =
      if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then
        if eqb_template_term (trans (D.ic_reduct d)) (trans (tCase ci p c brs))
        then Some (trans (tCase ci p c brs)) else reduce (trans_local Γ) (trans (D.ic_reduct d))
      else Some (trans (tCase ci p c brs))) /\
    (constructor_fields_are_proofs d.(D.ic_cdecl) = true -> guard = true -> ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥)}}.
Proof.
  destruct (template_singleton_motive wfΣ d typed block body) as [R [motive left]].
  destruct (template_singleton_branch_type wfΣ d typed block body) as [B [branch right]].
  exists R, B. intros reduce sort_of compare guard compared correct.
  split.
  - exact (template_singleton_guard_correct wfΣ d typed left right correct).
  - split.
    + exact (template_case_step_singleton reduce sort_of compare body lookup
        motive branch compared).
    + intros fields accepted. subst guard.
      exact (template_singleton_accepted_sound wfΣ d fields typed left right correct).
Qed.
End SingletonComputation.
End TemplateConversionSingleton.

(** * [TemplateConversionCaseSimulation] *)
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
Module TemplateConversionCaseSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed simulation of direct Template case evaluation. *)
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

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.


Section RelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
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
 rw (template_case_step_iota wfΣ translated universes head sort_of compare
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
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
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
 pose proof (raw_branches := f_equal (map template_erased_branch) d.(D.ic_one_branch)).
 cbn [map] in raw_branches. rw -raw_branches in read.
 rw template_constructor_proof_fields in read.
 destruct (constructor_fields_are_proofs d.(D.ic_cdecl)) eqn:fields; cbn in read.
 2: { injection read as <-. now apply template_head_origin_self. }
 destruct accepted.
 2: { injection read as <-. now apply template_head_origin_self. }
 pose proof (Ltyped := (cumul_typing wfΣ _ Conv _ _ _ left).2).
 pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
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
End TemplateConversionCaseSimulation.

(** * [TemplateConversionEvaluation] *)
Module TemplateConversionEvaluation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Mutual evaluator and reader soundness, conditional on singleton guard comparison soundness. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionSimulations.TemplateConversionApplication TemplateConversionCaseSimulation.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section EvaluationStep.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 template_infer declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 template_sort declarations universes n (trans_local Γ) (trans t) = Some s ->
 ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis comparisons : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 template_compare_with n (template_compare_worker declarations universes n)
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

(** Every recursive operation in this clause has strictly smaller fuel. *)
Theorem template_head_origin_step {Γ t A raw}
 (typed : typing Σ Γ t A)
 (read : template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_head_origin Σ Γ t A raw ∥.
Proof.
 destruct t;
 try solve [exact (template_head_origin_simple_step wfΣ translated universes n heads typed I read)].
 - exact (template_application_head_origin_step wfΣ hInj declarations universes n heads typed read).
 - exact (template_case_head_origin_step wfΣ hInj translated universes n heads comparisons typed read).
 - exact (template_projection_head_origin_step wfΣ hInj declarations universes n heads typed read).
Qed.
End EvaluationStep.

Section EvaluationSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

(** The remaining recursive dependency is positive comparison soundness for
    singleton guards. Reader and evaluator recursion is discharged here. *)
Theorem template_evaluation_sound_of_comparisons
 (comparisons : forall fuel Γ A s t u,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥) :
 forall fuel,
 (forall Γ t A raw, typing Σ Γ t A ->
   template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_head_origin Σ Γ t A raw ∥) /\
 (forall Γ t A raw, typing Σ Γ t A ->
   template_infer declarations universes fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_reader_origin Σ Γ t raw ∥) /\
 (forall Γ t A s, typing Σ Γ t A ->
   template_sort declarations universes fuel (trans_local Γ) (trans t) = Some s ->
   ∥ typing Σ Γ t (tSort s) ∥).
Proof.
 intro fuel. induction fuel as [|n [heads [readers sorts]]].
 - split.
   + intros Γ t A raw typed read. discriminate read.
   + split; intros Γ t A raw typed read; discriminate read.
 - split.
   + intros Γ t A raw typed read.
     exact (template_head_origin_step wfΣ hInj translated universes n
       heads (comparisons n) typed read).
   + split.
     * intros Γ t A raw typed read.
       exact (template_reader_origin_step wfΣ hInj hNorm translated universes n
         heads readers sorts typed read).
     * intros Γ t A s typed read.
       exact (template_sort_origin_step wfΣ universes n heads readers typed read).
Qed.
End EvaluationSoundness.
End TemplateConversionEvaluation.

(** * [TemplateConversionArgumentTypes] *)
From MetaRocq.PCUIC Require PCUICSubstCongr.
Module TemplateConversionArgumentTypes.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declared argument telescopes for direct neutral comparison. *)

(** Typed origins for the mutually recursive Template evaluator and reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.


Inductive template_argument_types {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
 term -> list term -> Type :=
| template_argument_types_nil C s : typing Σ Γ C (tSort s) ->
    template_argument_types Σ Γ C []
| template_argument_types_cons C s na sa sb A B a args :
    cumulSpec0 typing Σ Γ Conv C (tProd na sa sb A B) (tSort s) ->
    typing Σ Γ a A -> template_argument_types Σ Γ (subst0 [a] B) args ->
    template_argument_types Σ Γ C (a :: args).
Derive Signature for template_argument_types.

Section ArgumentTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_argument_types_sorted {Γ C args}
 (walk : template_argument_types Σ Γ C args) : ∑ s, typing Σ Γ C (tSort s).
Proof.
 destruct walk.
 - now eexists.
 - eexists. exact (cumul_typing wfΣ _ Conv _ _ _ c).1.
Qed.

Lemma template_argument_types_convert {Γ C D args s}
 (converted : cumulSpec0 typing Σ Γ Conv C D (tSort s))
 (walk : template_argument_types Σ Γ C args) : template_argument_types Σ Γ D args.
Proof.
 destruct walk.
 - eapply template_argument_types_nil.
   exact (cumul_typing wfΣ _ Conv _ _ _ (conv_retarget (wfΣ := wfΣ) converted t)).2.
 - pose proof (comparison := conv_retarget (wfΣ := wfΣ) converted
     (cumul_typing wfΣ _ Conv _ _ _ c).1).
   eapply template_argument_types_cons; [|exact t|exact walk].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ comparison).2)|
     now apply cumul_Sym|exact c].
Qed.

Lemma template_telescope_argument_types tel : forall Γ s T σ args,
 ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
 typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
   (tSort (it_sort_of_prod (List.rev tel) s)) ->
 template_argument_types Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) args.
Proof.
 induction tel as [|[na [body|] A sd] tel ih]; intros Γ s T σ args instances sorted;
   destruct args as [|a args].
 all: try solve [eapply template_argument_types_nil; exact sorted].
 - cbn [subst_telescope subst_context fold_context_k] in instances. depelim instances.
 - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
   rw template_telescope_product_cons in sorted |- *. cbn [mkProd_or_LetIn subst] in sorted |- *.
   pose proof (step := ComputationalSoundness.let_step_comparison_sound wfΣ sorted).
   destruct (annotated_let_body sorted) as [judge body_sorted].
   pose proof (residual := substitution_let body_sorted).
   rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in residual.
   rw -(subst_app_telescope [subst0 σ body] σ 0 tel) in instances.
   pose proof (tail := ih Γ s T (subst0 σ body :: σ) (a::args) instances residual).
   apply (template_argument_types_convert (cumul_Sym typing Σ Γ Conv _ _ _ step)).
   now rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0).
 - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
   rw template_telescope_product_cons in sorted |- *. cbn [mkProd_or_LetIn subst] in sorted |- *.
   eapply template_argument_types_cons; [now apply cumul_Refl|exact t0|].
   pose proof (residual := substitution0 (inversion_Prod_codom sorted) t0).
   rw /subst1 -(subst_app_simpl [a] σ 0) in residual |- *.
   rw -(subst_app_telescope [a] σ 0 tel) in instances.
   exact (ih Γ s T (a::σ) args instances residual).
Qed.
End ArgumentTypes.

Import PCUICSubstCongr.
Import TemplateConversionPositive.

Section ExposedArgumentTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_argument_types_expose {Γ C a args na sa sb A B s}
 (walk : template_argument_types Σ Γ C (a::args))
 (exposed : cumulSpec0 typing Σ Γ Conv C (tProd na sa sb A B) (tSort s)) :
 typing Σ Γ a A * template_argument_types Σ Γ (subst0 [a] B) args.
Proof.
 depelim walk.
 pose proof (old_sorted := (cumul_typing wfΣ _ Conv _ _ _ c).2).
 pose proof (at_old_sort := conv_retarget (wfΣ := wfΣ) exposed (cumul_typing wfΣ _ Conv _ _ _ c).1).
 pose proof (new_sorted := (cumul_typing wfΣ _ Conv _ _ _ at_old_sort).2).
 assert (products : cumulSpec0 typing Σ Γ Conv (tProd na0 sa0 sb0 A0 B0)
     (tProd na sa sb A B) (tSort s0)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) old_sorted)|
     now apply cumul_Sym|exact at_old_sort]. }
 destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ old_sorted new_sorted products)
   as [names [sorts [wf_sorts [codom_sorts [wf_codom [domains codomains]]]]]].
 split.
 - eapply type_Cumul; [exact t|exact (cumul_typing wfΣ _ Conv _ _ _ domains).2|exact domains].
 - apply (template_argument_types_convert wfΣ
     (conv_boundary_subst0_cong (wfΣ := wfΣ) (inversion_Prod_codom old_sorted) codomains
       t t (cumul_Refl typing Σ Γ Conv _ _ t)) walk).
Qed.

Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_declared_arguments_accepts args : forall Γ C other,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map trans args) (map trans other) = Some true ->
 ∥ All2 (ComputationalSoundness.retypable_conv Σ Γ) args other ∥.
Proof.
 induction args as [|a args ih]; intros Γ C other left right computed;
   destruct other as [|b other]; try discriminate computed.
 - sq. constructor.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (template_argument_types_sorted wfΣ left) as [s sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   destruct (template_argument_types_expose left converted) as [typed_a tail_left].
   destruct (template_argument_types_expose right converted) as [typed_b tail_right].
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   rw -erasedA in computed.
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance)) (trans a) (trans b))
     as [accepted|] eqn:compared; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (terms _ _ _ _ _ _ domain (template_binder_relevance_sort binder) typed_a typed_b compared)
     as [arguments].
   pose proof (codomain := inversion_Prod_codom sortedH).
   pose proof (type_agreement := conv_subst0 (wfΣ := wfΣ) codomain typed_b typed_a
     (cumul_Sym typing Σ Γ Conv _ _ _ arguments)).
   pose proof (tail_right' := template_argument_types_convert wfΣ type_agreement tail_right).
   rw -erasedB -(trans_subst B [a] 0) in computed.
   destruct (ih Γ (subst0 [a] B) other tail_left tail_right' computed) as [tail].
   sq. constructor; [|exact tail].
   intros A' typed. exact (conv_retarget (wfΣ := wfΣ) arguments typed).
Qed.
End ExposedArgumentTypes.

Theorem template_argument_types_of_telescope {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) Γ tel s T args
 (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
 (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) :
 template_argument_types Σ Γ (it_mkProd_or_LetIn tel s T) args.
Proof.
 pose proof (walk := template_telescope_argument_types wfΣ (List.rev tel) Γ s T [] args).
 rw subst_telescope_empty rev_involutive subst_empty in walk.
 exact (walk arguments sorted).
Qed.
End TemplateConversionArgumentTypes.

(** * [TemplateConversionGlobalPositive] *)
Module TemplateConversionGlobalPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for saturated inductive and constructor heads. *)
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


Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.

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
End TemplateConversionGlobalPositive.

(** * [TemplateConversionGlobalAgreement] *)
Module TemplateConversionGlobalAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative agreement for saturated inductive and constructor comparisons. *)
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


Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.


Import TemplateConversionGlobalPositive.
Import PCUICSubstCongr.
Section DeclaredArgumentAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_declared_arguments_agree args : forall Γ C other answer,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map trans args) (map trans other) = Some answer -> answer = true.
Proof.
 induction args as [|a args ih]; intros Γ C other answer left right pairs computed; depelim pairs.
 - now injection computed.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (template_argument_types_sorted wfΣ left) as [sortC sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   destruct (template_argument_types_expose wfΣ hInj left converted) as [typed_a tail_left].
   destruct (template_argument_types_expose wfΣ hInj right converted) as [typed_b tail_right].
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   rw -erasedA in computed.
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance)) (trans a) (trans y))
     as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (atA := conv_retarget (wfΣ := wfΣ) arguments typed_a).
   pose proof (yes := complete _ _ _ _ _ _ _ domain (template_binder_relevance_sort binder)
     typed_a typed_b atA compared). subst accepted.
   pose proof (codomain := inversion_Prod_codom sortedH).
   pose proof (type_agreement := conv_subst0 (wfΣ := wfΣ) codomain typed_b typed_a
     (cumul_Sym typing Σ Γ Conv _ _ _ atA)).
   pose proof (tail_right' := template_argument_types_convert wfΣ type_agreement tail_right).
   rw -erasedB -(trans_subst B [a] 0) in computed.
   exact (ih Γ (subst0 [a] B) l' answer tail_left tail_right' pairs computed).
Qed.
End DeclaredArgumentAgreement.

Lemma template_global_heads_agree {cf : checker_flags} {Σ : global_env_ext}
 declarations fuel Γ h g answer
 (agreement : template_global_head_agree Σ h g)
 (computed : template_compare_neutral declarations (template_constraint_universes Σ) fuel Γ h g = Some answer) :
 answer = true.
Proof.
 destruct h; destruct g; try contradiction agreement;
   destruct agreement as [family instances]; subst ind0.
 all: try (destruct instances as [index instances]; subst idx0).
 all: destruct fuel as [|fuel].
 all: cbn [template_compare_neutral] in computed;
   fold template_compare_neutral template_compare_worker template_whnf template_infer template_sort in computed.
 all: destruct (TemplateSyntacticComparison.template_syntax_equal _ _ _); [now injection computed|].
 all: try discriminate.
 all: rw ReflectEq.eqb_refl ?Nat.eqb_refl /= in computed.
 all: change ((template_constraint_universes Σ).(template_instance_compare) u u0 = Some answer) in computed.
 all: rw template_constraint_instance_eqb in computed.
 all: assert (accepted : normal_form_eqb Σ (normal_instance u) (normal_instance u0) = true)
   by (now apply normal_instance_eqb_spec).
 all: rw accepted in computed; now injection computed.
Qed.

Section GlobalSpineAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_declared_spines_agree {Γ h g args other answer}
 (left_head : template_global_head h = true) (right_head : template_global_head g = true)
 (agreement : template_global_head_agree Σ h g)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (readers : forall raw, infer (trans_local Γ) h = Some raw ->
   ∥ ∑ C, (trans C = raw) * (template_argument_types Σ Γ C args * template_argument_types Σ Γ C other) ∥)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (Ast.mkApps h (map trans args)) (Ast.mkApps g (map trans other)) = Some answer) : answer = true.
Proof.
 destruct args as [|a args]; depelim pairs.
 - exact (template_global_heads_agree declarations (S n) _ _ _ _ agreement computed).
 - rw (template_global_mkApps h _ _ left_head) (template_global_mkApps g _ _ right_head)
     template_neutral_application_next in computed.
   fold (map trans args) (map trans l') in computed.
   destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
     (Ast.tApp h (trans a :: map trans args)) (Ast.tApp g (trans y :: map trans l')));
     [now injection computed|].
   destruct (template_compare_neutral declarations universes n (trans_local Γ) h g)
     as [metadata|] eqn:checked_heads; [|discriminate].
   pose proof (yes := template_global_heads_agree declarations n _ _ _ _ agreement checked_heads). subst metadata.
   destruct (infer (trans_local Γ) h) as [rawC|] eqn:read; [|discriminate].
   destruct (readers _ eq_refl) as [[C [erased [walk_left walk_right]]]].
   rw -erased in computed.
   eapply template_compare_declared_arguments_agree;
     [exact wfΣ|exact hInj|exact heads| |exact walk_left|exact walk_right| |exact computed].
   2: now constructor.
   intros Δ X sx rx x1 x2 result sorted same left right converted compared.
   apply (complete Δ X sx x1 x2 result sorted left right converted).
   exact (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) compared).
Qed.
End GlobalSpineAgreement.

Section SourceGlobalAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Theorem template_neutral_inductives_agree {Γ ind u v args other A B md id answer}
 (left : typing Σ Γ (tInd ind u args) A) (right : typing Σ Γ (tInd ind v other) B)
 (declared : declared_inductive Σ ind md id)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tInd ind u args)) (trans (tInd ind v other)) = Some answer) : answer = true.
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

 eapply (template_neutral_declared_spines_agree wfΣ hInj declarations n heads complete
   (h := Ast.tInd ind u) (g := Ast.tInd ind v) eq_refl eq_refl (conj eq_refl instances) pairs); [|exact computed].
 intros raw read. destruct n as [|m]; [discriminate read|].
 rw (template_infer_bare_inductive wfΣ translated universes m Γ ind u md id declared) in read.
 injection read as <-. sq. eexists. split; [rw (template_inductive_arity wfΣ declared); reflexivity|].
 exact (walk_left, walk_right).
Qed.
Theorem template_neutral_constructors_agree {Γ ind k u v args other A B md id cd answer}
 (left : typing Σ Γ (tConstruct ind k u args) A) (right : typing Σ Γ (tConstruct ind k v other) B)
 (declared : declared_constructor Σ (ind,k) md id cd)
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (pairs : All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind k v other)) = Some answer) : answer = true.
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

 eapply (template_neutral_declared_spines_agree wfΣ hInj declarations n heads complete
   (h := Ast.tConstruct ind k u) (g := Ast.tConstruct ind k v) eq_refl eq_refl (conj eq_refl (conj eq_refl instances)) pairs); [|exact computed].
 intros raw read. destruct n as [|m]; [discriminate read|].
 rw (template_infer_constructor_type wfΣ translated universes m Γ ind k u md id cd declared cu) in read.
 injection read as <-. sq. eexists. split; [rw (template_constructor_arity wfΣ declared); reflexivity|].
 exact (walk_left, walk_right).
Qed.
End SourceGlobalAgreement.
End TemplateConversionGlobalAgreement.

(** * [TemplateConversionCaseAgreement] *)
Module TemplateConversionCaseAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative branch agreement preserved by successful Template case comparison. *)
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

Import TemplateConversionCasePositive TemplateConversionAgreement PCUICConversionCongruence.
Import PCUICEquality PCUICRenameTyp.

Import TemplateConversionGlobalPositive TemplateConversionPositive TemplateConversionCaseTelescope.

Section NeutralCaseAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_case_branches_at_agree {Γ ci md id p c brs T rawmd rawid brs' typs answer}
 (left : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (agreement : cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs)
 (computed : template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid
   (template_erased_predicate p) 0 (map template_erased_branch brs) (map template_erased_branch brs') = Some answer) :
 answer = true.
Proof.
 destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
 destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
 pose proof (relevant := template_case_branch_relevance side).
 assert (walk : forall k ctors bs bs' typs answer,
   All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) k ctors bs ->
   cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p bs bs' typs ->
   template_compare_case_branches_at compare (trans_local Γ) ci rawmd rawid (template_erased_predicate p)
     k (map template_erased_branch bs) (map template_erased_branch bs') = Some answer -> answer = true).
 { intros k ctors bs bs' result_types result_answer jl.
   induction jl as [|k cd br ctors bs judge tail ih] in bs', result_types, result_answer |- *; intros related checked.
   - depelim related. now injection checked.
   - depelim related. destruct judge as [hd jleft].
     cbn [map template_compare_case_branches_at] in checked.
     rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map (proj2 hd) in checked.
     cbn in checked.
     change (map decl_name (bcontext br)) with (Ast.bcontext (template_erased_branch br)) in checked.
     rw (template_case_branch_application wfΣ hd side block body jleft.1) in checked.
     destruct (template_context_names _ _) as [names|]; [|discriminate].
     change (Ast.bbody (template_erased_branch br)) with (trans br.(bbody)) in checked.
     change (Ast.bbody (template_erased_branch y)) with (trans y.(bbody)) in checked.
     destruct (compare _ _ _ (trans br.(bbody)) (trans y.(bbody))) as [accepted|] eqn:compared; [|discriminate].
     rw (template_compare_relevance_only declarations universes n _ _ _ _ _ _ relevant) in compared.
     assert (context_trans : trans_local (Γ ,,, inst_case_branch_context p br) =
       trans_local (inst_case_branch_context p br) ++ trans_local Γ) by apply map_app.
     rw -context_trans in compared.
     assert (left_context : (case_branch_type ci.(ci_ind) md id p br
       (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).1 = inst_case_branch_context p br).
     { change (case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd = inst_case_branch_context p br).
       exact (case_branch_context_eq jleft.1). }
     lazymatch goal with entry : cumul_branch _ _ _ _ _ _ |- _ =>
       pose proof (converted := entry.2) end.
     cbn beta in converted. rw -left_context in converted compared.
     pose proof (retargeted := conv_retarget (wfΣ := wfΣ) converted jleft.2.2.1).
     pose proof (typed_bodies := cumul_typing wfΣ _ Conv _ _ _ retargeted).
     pose proof (yes := complete _ _ _ _ _ _ jleft.2.2.2 typed_bodies.1 typed_bodies.2 retargeted compared).
     subst accepted. exact (ih _ _ _ related checked). }
 exact (walk _ _ _ _ _ _ judges agreement computed).
Qed.

Theorem template_neutral_case_components_agree {Γ ci p p' c c' brs brs' T U md id typs indices answer}
 (left : typing Σ Γ (tCase ci p c brs) T) (right : typing Σ Γ (tCase ci p' c' brs') U)
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (predicate : cumul_predicate (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
   (compare_universe Σ Conv) Γ p p' (List.rev (ind_telescope md id p.(puinst))) p.(psort))
 (scrutinees : cumulSpec0 typing Σ Γ Conv c c'
   (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
 (branches : cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p brs brs' typs)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci p' c' brs')) = Some answer) : answer = true.
Proof.
 change (template_compare_neutral declarations universes (S n) (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci (template_erased_predicate p') (trans c') (map template_erased_branch brs')) = Some answer) in computed.
 rw template_neutral_case_next in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))
   (Ast.tCase ci (template_erased_predicate p') (trans c') (map template_erased_branch brs'))) eqn:shortcut.
 - now injection computed.
 - unfold template_compare_case_step in computed. rw ReflectEq.eqb_refl in computed.
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   rw lookup in computed.
   change (Ast.pinvert (template_erased_predicate p)) with (Some (map trans p.(pindices))) in computed.
   change (Ast.pinvert (template_erased_predicate p')) with (Some (map trans p'.(pindices))) in computed.
   cbn iota beta in computed.
   destruct predicate as [arguments [instances [contexts returned]]].
   assert (instance_test : universes.(template_instance_compare) p.(puinst) p'.(puinst) = Some true).
   { rw template_constraint_instance_eqb. f_equal. now apply normal_instance_eqb_spec. }
   change (Ast.puinst (template_erased_predicate p)) with p.(puinst) in computed.
   change (Ast.puinst (template_erased_predicate p')) with p'.(puinst) in computed.
   change (Ast.pparams (template_erased_predicate p)) with (map trans p.(pparams)) in computed.
   change (Ast.pparams (template_erased_predicate p')) with (map trans p'.(pparams)) in computed.
   rw instance_test in computed.
   destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
   pose proof side as side0. destruct side0 as [_ _ cu _ _ _ _ ind_inst _ _ _ _].
   pose proof (wfΓ := typing_wf_local left).
   assert (telescope_wf : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id p.(puinst))))).
   { rw List.rev_involutive. exact (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared cu).1. }
   rw (template_inductive_telescope_trans _ _ _ _ _ _ block body) -!map_app in computed.
   destruct (template_compare_telescope _ _ _ _ _) as [walked|] eqn:walk_test; [|discriminate].
   pose proof (yes := template_compare_telescope_complete wfΣ compare
     (fun Γ A s r t u b sorted same l r' cv c => complete Γ A s t u b sorted l r' cv
       (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c)) Γ _ _ _ _
     (sq telescope_wf) arguments walk_test). subst walked.
   assert (node_left : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
     (tSort (subst_instance p.(puinst) id.(ind_sort)))) by (eapply type_Ind; eassumption).
   pose proof (retargeted := conv_retarget (wfΣ := wfΣ) scrutinees hc).
   destruct (compare _ _ _ (trans c) (trans c')) as [scrutinee|] eqn:scrutinee_test; [|discriminate].
   rw (template_translated_sort _ _ _ _ _ _ body) in scrutinee_test.
   change (Ast.mkApps (Ast.tInd ci.(ci_ind) p.(puinst)) (map trans (p.(pparams) ++ p.(pindices))))
     with (trans (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))) in scrutinee_test.
   pose proof (typed_scrutinees := cumul_typing wfΣ _ Conv _ _ _ retargeted).
   pose proof (yes := complete _ _ _ _ _ _ node_left typed_scrutinees.1 typed_scrutinees.2
     retargeted scrutinee_test). subst scrutinee.
   rw (template_predicate_context_source wfΣ declared side block body) in computed.
   assert (context_trans : trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p) =
     trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ) by apply map_app.
   rw -context_trans in computed.
   change (Ast.preturn (template_erased_predicate p)) with (trans p.(preturn)) in computed.
   change (Ast.preturn (template_erased_predicate p')) with (trans p'.(preturn)) in computed.
   destruct (template_compare_types _ _ (trans p.(preturn)) (trans p'.(preturn))) as [returns|] eqn:return_test; [|discriminate].
   rw (template_compare_types_at_sort declarations universes n _ p.(psort)) in return_test.
   assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id)) by (destruct side; assumption).
   rw -(case_predicate_context_eq cache) in returned.
   assert (sort_sort : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) (tSort p.(psort))
     (tSort (Sort.super p.(psort)))).
   { eapply type_Sort; [exact (typing_wf_local hret)|exact (typing_wf_sort wfΣ hret)]. }
   pose proof (typed_returns := cumul_typing wfΣ _ Conv _ _ _ returned).
   pose proof (yes := complete _ _ _ _ _ _ sort_sort typed_returns.1 typed_returns.2 returned return_test).
   subst returns.
   exact (template_case_branches_at_agree left declared block body branches computed).
Qed.

Theorem template_neutral_cases_agree {Γ ci ci' p p' c c' brs brs' T U answer}
 (left : typing Σ Γ (tCase ci p c brs) T) (right : typing Σ Γ (tCase ci' p' c' brs') U)
 (agreement : declarative_neutral_agree Σ Γ (tCase ci p c brs) (tCase ci' p' c' brs'))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = Some answer) : answer = true.
Proof.
 depelim agreement. eapply (template_neutral_case_components_agree left right); eassumption.
Qed.
End NeutralCaseAgreement.
End TemplateConversionCaseAgreement.

(** * [TemplateConversionRecursiveAgreement] *)
Module TemplateConversionRecursiveAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative recursive-block agreement preserved by Template comparison. *)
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

Import TemplateConversionAgreement TemplateConversionPositive PCUICConversionCongruence.

Section RecursiveAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis sound : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types_sound : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_recursive_agree {Γ ds es k l T U answer} is_cofix
 (left : typing Σ Γ (template_recursive_source is_cofix ds k) T)
 (right : typing Σ Γ (template_recursive_source is_cofix es l) U)
 (agreement : declarative_neutral_agree Σ Γ
   (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es l))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) = Some answer) : answer = true.
Proof.
 assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
   All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
 { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|exact (fix_block_data (sq wfΣ) (sq left))]. }
 assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
   All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
 { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|exact (fix_block_data (sq wfΣ) (sq right))]. }
 destruct left_data as [[lt lb]], right_data as [[rt rb]].
 refine ((proj2 (template_compare_recursive_correct wfΣ hInj hNorm declarations universes n is_cofix
   (sq left) (sq right) _ _ answer computed)) (sq agreement)).
 - intros index d e selected selected' b read.
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ lt selected))) as [ld].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ rt selected'))) as [rd].
   rw (template_compare_types_at_sort declarations universes n _ d.(dsort)) in read.
   assert (sort_sort : typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))))
     by (eapply type_Sort; [exact (typing_wf_local ld)|exact (typing_wf_sort wfΣ ld)]).
   split.
   + intro yes. subst b. exact (types_sound _ _ _ _ _ ld rd read).
   + intros [converted].
     exact (complete _ _ _ _ _ _ sort_sort ld (cumul_typing wfΣ _ Conv _ _ _ converted).2 converted read).
 - intros index d e selected selected' [moved] b read.
   pose proof (declared := All_nth_error _ _ _ _ _ lt selected).
   destruct (def_type_typing (sq declared)) as [sorted].
   destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb selected))) as [ld].
   destruct (def_lifted_sorting (sq wfΣ) (sq ld) (sq sorted)) as [lifted].
   rw -(template_compare_relevance_only declarations universes n _ _ d.(dsort) _ _ _
     (eq_sym (template_binder_relevance_sort declared))) in read.
   split.
   + intro yes. subst b. exact (sound _ _ _ _ _ lifted ld moved read).
   + intros [converted]. exact (complete _ _ _ _ _ _ lifted ld moved converted read).
Qed.
End RecursiveAgreement.
End TemplateConversionRecursiveAgreement.

(** * [TemplateConversionRecursivePositive] *)
Module TemplateConversionRecursivePositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for recursive block comparison. *)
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

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete TemplateConversionPositive.


Lemma template_compare_list_positive_trace {X} (check : X -> X -> option bool) xs ys
 (computed : template_compare_list check xs ys = Some true) :
 All2 (fun x y => check x y = Some true) xs ys.
Proof.
 revert ys computed. induction xs as [|x xs ih]; intros [|y ys] computed;
   cbn [template_compare_list] in computed; try discriminate.
 - constructor.
 - destruct (check x y) as [b|] eqn:checked; [|discriminate].
   destruct b; [|discriminate]. constructor; [exact checked|now apply ih].
Qed.

Lemma template_compare_block_positive_trace compare_type compare_body ds es
 (computed : template_compare_block compare_type compare_body
   (map template_erased_definition ds) (map template_erased_definition es) = Some true) :
 All2 (fun d e => compare_type (trans d.(dtype)) (trans e.(dtype)) = Some true) ds es *
 All2 (fun d e => compare_body (template_erased_definition d) (trans d.(dbody)) (trans e.(dbody)) = Some true) ds es.
Proof.
 unfold template_compare_block in computed. rw !template_compare_list_map in computed.
 cbn [template_erased_definition] in computed.
 destruct (template_compare_list _ ds es) as [b|] eqn:types; [|discriminate].
 destruct b; [|discriminate]. split.
 - pose proof (pairs := template_compare_list_positive_trace _ _ _ types).
   eapply All2_impl; [exact pairs|]. intros d e pair.
   change ((if Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) then compare_type (trans d.(dtype)) (trans e.(dtype)) else Some false) = Some true) in pair.
   destruct (Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)); [exact pair|discriminate].
 - exact (template_compare_list_positive_trace _ _ _ computed).
Qed.

Section RecursiveAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis accepts : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.

Theorem template_recursive_block_accepts {Γ ds es}
 (context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
 (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
 (right_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥)
 (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
 (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
 (computed : template_compare_recursive_block compare (trans_local Γ)
   (map template_erased_definition ds) (map template_erased_definition es) = Some true) :
 ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
   (compare_sort Σ Conv) Γ ds es ∥.
Proof.
 assert (context_trans : trans_local (Γ ,,, fix_context ds) =
     template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
 { change (map trans_decl (fix_context ds ++ Γ) = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
   change (trans_local (fix_context ds) ++ trans_local Γ = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
 unfold template_compare_recursive_block in computed.
 destruct (template_compare_block_positive_trace _ _ _ _ computed) as [type_trace bodies].
 refine ((proj1 (template_compare_block_correct wfΣ hInj hNorm _ _ context
   left_types right_types left_bodies right_bodies _ _ computed)) eq_refl).
 - intros k d e selected selected' b checked.
   pose proof (accepted := All2_nth_error k d e type_trace selected selected').
   rw accepted in checked. injection checked as <-. split; [intro trivial|reflexivity].
   destruct left_types as [lt], right_types as [rt].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ lt selected))) as [ld].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ rt selected'))) as [rd].
   rw (template_compare_types_at_sort declarations universes n _ d.(dsort)) in accepted.
   assert (sort_sort : typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))))
     by (eapply type_Sort; [exact (typing_wf_local ld)|exact (typing_wf_sort wfΣ ld)]).
   exact (types _ _ _ _ _ ld rd accepted).
 - intros k d e selected selected' moved b checked.
   pose proof (accepted := All2_nth_error k d e bodies selected selected').
   rw accepted in checked. injection checked as <-. split; [intro trivial|reflexivity].
   destruct left_types as [lt], left_bodies as [lb], moved as [rd].
   pose proof (declared := All_nth_error _ _ _ _ _ lt selected).
   destruct (def_type_typing (sq declared)) as [sorted].
   destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb selected))) as [ld].
   destruct (def_lifted_sorting (sq wfΣ) (sq ld) (sq sorted)) as [lifted].
   cbn [template_erased_definition TemplateBasicAst.dtype TemplateBasicAst.dname] in accepted.
   rw length_map -fix_context_length -trans_lift -context_trans in accepted.
   rw -(template_compare_relevance_only declarations universes n _ _ d.(dsort) _ _ _
     (eq_sym (template_binder_relevance_sort declared))) in accepted.
   exact (accepts _ _ _ _ _ lifted ld rd accepted).
Qed.
End RecursiveAcceptance.

Section NeutralRecursiveAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_recursive_accepts {Γ ds es k l T U} is_cofix
 (left : typing Σ Γ (template_recursive_source is_cofix ds k) T)
 (right : typing Σ Γ (template_recursive_source is_cofix es l) U)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (template_recursive_source is_cofix ds k)
   (template_recursive_source is_cofix es l) T ∥.
Proof.
 assert (step : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) =
   if TemplateSyntacticComparison.template_syntax_equal (S n)
     (trans (template_recursive_source is_cofix ds k))
     (trans (template_recursive_source is_cofix es l)) then Some true else
   if Nat.eqb k l then template_compare_recursive_block compare (trans_local Γ)
     (map template_erased_definition ds) (map template_erased_definition es) else Some false).
 { destruct is_cofix; reflexivity. }
 rw step in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (Nat.eqb k l) eqn:indices; [|discriminate].
   apply Nat.eqb_eq in indices. subst l.
   assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
   { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|
       exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
   assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
       All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|
       exact (fix_block_data (sq wfΣ) (sq left))]. }
   assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
       All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|
       exact (fix_block_data (sq wfΣ) (sq right))]. }
   assert (context_trans : trans_local (Γ ,,, fix_context ds) =
       template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
   { change (map trans_decl (fix_context ds ++ Γ) = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
     change (trans_local (fix_context ds) ++ trans_local Γ = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
   destruct (template_recursive_block_accepts wfΣ hInj hNorm declarations universes n terms types left_context
     (map_squash fst left_data) (map_squash fst right_data)
     (map_squash snd left_data) (map_squash snd right_data) computed) as [block].
   apply sq. destruct is_cofix.
   + destruct (inversion_tCoFix (wfΣ := wfΣ) left)
       as [decl [local [guard [selected [ltypes [bodies wf_block]]]]]].
     destruct (inversion_tCoFix (wfΣ := wfΣ) right)
       as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
     eapply conversion_retype; [exact wfΣ| |exact left].
     eapply cumul_CoFix; eassumption.
   + destruct (inversion_tFix (wfΣ := wfΣ) left)
       as [decl [local [guard [selected [ltypes [bodies wf_block]]]]]].
     destruct (inversion_tFix (wfΣ := wfΣ) right)
       as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
     eapply conversion_retype; [exact wfΣ| |exact left].
     eapply cumul_Fix; eassumption.
Qed.
End NeutralRecursiveAcceptance.
End TemplateConversionRecursivePositive.

(** * [TemplateConversionNeutralAgreement] *)
Module TemplateConversionNeutralAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Successful neutral comparison respects declarative head agreement. *)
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

Import TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionGlobalPositive TemplateConversionRecursivePositive TemplateConversionCasePositive.

Import PCUICEquality.
Import TemplateConversionAgreement TemplateConversionCaseAgreement TemplateConversionRecursiveAgreement.

Lemma template_neutral_constants_agree {cf : checker_flags} {Σ : global_env_ext}
 declarations n Γ kn u v answer
 (instances : cmp_universe_instance (compare_universe Σ Conv) u v)
 (computed : template_compare_neutral declarations (template_constraint_universes Σ) (S n) Γ
   (Ast.tConst kn u) (Ast.tConst kn v) = Some answer) : answer = true.
Proof.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tConst kn u) (Ast.tConst kn v) then Some true else
   if eqb kn kn then (template_constraint_universes Σ).(template_instance_compare) u v
   else Some false) = Some answer) in computed.
 rw ReflectEq.eqb_refl in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (Ast.tConst kn u) (Ast.tConst kn v));
   [now injection computed|].
 rw template_constraint_instance_eqb in computed.
 assert (equal : normal_form_eqb Σ (normal_instance u) (normal_instance v) = true)
   by (now apply normal_instance_eqb_spec).
 rw equal in computed. now injection computed.
Qed.

Section NeutralAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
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
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis terms_sound : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types_sound : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis neutral_sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 declarative_neutral_agree Σ Γ t u ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_agreement_step {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : declarative_neutral_agree Σ Γ t u)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 pose proof agreement as original. depelim agreement.
 - rw template_compare_neutral_rels Nat.eqb_refl in computed. now injection computed.
 - eapply template_neutral_constants_agree; eassumption.
 - exact (template_neutral_source_applications_agree wfΣ hInj declarations universes n
     heads readers complete neutral_sound neutral_complete left right eq_refl eq_refl
     left_ready right_ready original computed).
 - exact (template_neutral_cases_agree wfΣ translated n complete left right original computed).
 - exact (template_neutral_projections_agree wfΣ declarations universes n neutral_complete
     left right left_ready right_ready original computed).
 - exact (template_neutral_recursive_agree wfΣ hInj hNorm declarations universes n terms_sound types_sound complete
     false left right original computed).
 - exact (template_neutral_recursive_agree wfΣ hInj hNorm declarations universes n terms_sound types_sound complete
     true left right original computed).
Qed.
End NeutralAgreement.
End TemplateConversionNeutralAgreement.

(** * [TemplateConversionHeadAgreement] *)
Module TemplateConversionHeadAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Head agreement shared by direct Template comparison proofs. *)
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


Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.


Import TemplateConversionGlobalPositive.
Import PCUICSubstCongr.

Inductive template_declarative_head_agree {cf : checker_flags} (Σ : global_env_ext) Γ : term -> term -> Type :=
| tdha_neutral t u : declarative_neutral_agree Σ Γ t u -> template_declarative_head_agree Σ Γ t u
| tdha_ind ind u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tInd ind u args) (tInd ind v other)
| tdha_constructor ind k u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tConstruct ind k u args) (tConstruct ind k v other).
Derive Signature for template_declarative_head_agree.

Import TemplateConversionNeutralAgreement TemplateConversionGlobalAgreement.
Section AllHeadAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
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
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis terms_sound : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types_sound : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis neutral_sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis head_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.


Theorem template_head_agreement_step {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : template_declarative_head_agree Σ Γ t u)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 assert (neutral_complete : forall Γ t u A B answer,
   typing Σ Γ t A -> typing Σ Γ u B -> template_head_ready (trans t) -> template_head_ready (trans u) ->
   declarative_neutral_agree Σ Γ t u ->
   template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true).
 { intros Γ' t' u' A' B' b typed_t typed_u ready_t ready_u related read.
   exact (head_complete _ _ _ _ _ _ typed_t typed_u ready_t ready_u (tdha_neutral Σ Γ' t' u' related) read). }
 depelim agreement.
 - exact (template_neutral_agreement_step wfΣ hInj hNorm translated n heads readers complete
     terms_sound types_sound neutral_sound neutral_complete left right left_ready right_ready d computed).
 - destruct (inversion_tInd left) as [md [id [context [declared rest]]]].
   exact (template_neutral_inductives_agree wfΣ hInj translated n heads sorts complete
     left right declared c a computed).
 - destruct (inversion_tConstruct left) as [md [id [cd [context [declared rest]]]]].
   exact (template_neutral_constructors_agree wfΣ hInj translated n heads sorts complete
     left right declared c a computed).
Qed.
End AllHeadAgreement.
End TemplateConversionHeadAgreement.

(** * [TemplateConversionNeutralPositive] *)
Module TemplateConversionNeutralPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for direct neutral comparison. *)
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

Import TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionGlobalPositive TemplateConversionRecursivePositive TemplateConversionCasePositive.

Section NeutralAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) (n : nat).
Local Abbreviation universes := (template_constraint_universes Σ).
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
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_accepts_step {Γ t u A B}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - pose proof (origins := template_neutral_ready_application_origin _ _ _ _ _ _ left_ready right_ready computed).
   rw (template_source_application_origin wfΣ hInj left)
     (template_source_application_origin wfΣ hInj right) in origins.
   destruct (isApp t) eqn:left_app.
   + assert (right_app : isApp u = true) by congruence.
     exact (template_neutral_source_applications_accepts wfΣ hInj declarations universes n
       heads readers terms neutrals shortcuts left right left_app right_app left_ready right_ready computed).
   + assert (right_app : isApp u = false) by congruence.
     pose proof (supported_left := template_source_supported left).
     pose proof (supported_right := template_source_supported right).
     pose proof (tags := template_neutral_ready_tag _ _ _ _ _ _ left_ready right_ready computed).
     destruct t; try discriminate left_app; try contradiction.
     all: destruct u; try discriminate right_app; try contradiction.
     all: try solve [eapply (template_neutral_projections_accepts wfΣ hInj declarations universes n neutrals shortcuts); eassumption].
     all: try solve [eapply (template_neutral_inductives_accepts wfΣ hInj translated n heads sorts terms shortcuts); eassumption].
     all: try solve [eapply (template_neutral_constructors_accepts wfΣ hInj translated n heads sorts terms shortcuts); eassumption].
     all: try solve [eapply (template_neutral_constants_accepts wfΣ declarations n shortcuts); eassumption].
     all: try solve [eapply (template_neutral_recursive_accepts wfΣ hInj hNorm declarations universes n terms types shortcuts false); eassumption].
     all: try solve [eapply (template_neutral_recursive_accepts wfΣ hInj hNorm declarations universes n terms types shortcuts true); eassumption].
     all: try solve [eapply (template_neutral_cases_accepts wfΣ hInj hNorm translated n terms types shortcuts); eassumption].
     all: try discriminate left_ready; try discriminate right_ready.
     all: cbn [trans template_syntactic_tag Ast.mkApps] in tags; try discriminate tags.
     all: try solve [rw template_compare_neutral_rels in computed; injection computed as same;
       apply Nat.eqb_eq in same; subst; sq; now apply cumul_Refl].
     all: try solve [
       lazymatch type of left with typing _ _ ?x _ =>
       lazymatch type of right with typing _ _ ?y _ =>
         destruct (template_neutral_global_spine_trace declarations n (trans_local Γ)
           (template_origin_head x) (template_origin_head y)
           (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
           eq_refl eq_refl shortcut computed) as [impossible _]; contradiction impossible
       end end].
     all: repeat match type of tags with
       | context [map trans ?args] => destruct args; cbn [trans Ast.mkApps map template_syntactic_tag] in tags
       end.
     all: try discriminate tags.
     all: cbn [template_compare_neutral] in computed; rw shortcut in computed; discriminate.
Qed.
End NeutralAcceptance.
End TemplateConversionNeutralPositive.

(** * [TemplateConversionRecordTelescope] *)
Module TemplateConversionRecordTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Record eta as a walk of the constructor's telescope: the Template walk
    over the parameters and the two sides' projections decides the
    conversion of the two record values. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICCtxInst PCUICGlobalEnv PCUICAnnotatedProjection.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionSimulations.TemplateConversionProjection TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionCase TemplateConversionCaseTelescope PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_translated_npars kn md raw
 (translated : trans_minductive_body kn md = Some raw) : raw.(Ast.Env.ind_npars) = md.(ind_npars).
Proof.
 unfold trans_minductive_body in translated. destruct (map_option_out _) as [bodies|]; [|discriminate].
 injection translated as <-. reflexivity.
Qed.

Lemma template_assumptions_map_terms (f : nat -> Ast.term -> Ast.term) ctx start :
 template_assumptions (mapi_rec (fun k d => TemplateBasicAst.map_decl (f k) d) ctx start) =
 template_assumptions ctx.
Proof.
 induction ctx as [|[na [b|] A] ctx ih] in start |- *;
   cbn [mapi_rec TemplateBasicAst.map_decl template_assumptions]; now rw ?ih.
Qed.

Lemma template_translated_eta_record kn ninds npars inst id rawid
 (translated : trans_one_ind_body kn ninds npars inst id = Some rawid) :
 template_eta_record rawid = eta_record id.
Proof.
 unfold trans_one_ind_body in translated.
 destruct id.(ind_kelim); [|discriminate]. injection translated as <-.
 unfold template_eta_record, eta_record.
 cbn. destruct id.(ind_ctors) as [|cd [|cd' ctors]]; try reflexivity.
 destruct id.(ind_indices) as [|d indices]; [|reflexivity].
 change (Nat.eqb #|map trans_projection_body id.(ind_projs)|
   (template_assumptions (abstract_block_context kn ninds npars inst (trans_local cd.(cstr_args)))) =
   Nat.eqb #|id.(ind_projs)| (context_assumptions cd.(cstr_args))).
 rw length_map.
 unfold abstract_block_context, mapi.
 rw template_assumptions_map_terms trans_context_assumptions. reflexivity.
Qed.

Lemma template_constructor_telescope_trans {cf : checker_flags} {Σ : global_env_ext} ind md cd rawmd inst
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
 template_constructor_telescope ind inst rawmd
   (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
 trans_local (List.rev (cstr_telescope ind md cd inst)).
Proof.
 unfold template_constructor_telescope.
 pose proof (parameters := template_translated_parameters _ _ _ block).
 assert (count : List.length rawmd.(Ast.Env.ind_params) = #|md.(ind_params)|).
 { now rw parameters trans_local_length. }
 rw count (template_constructor_fields_restored ind inst md rawmd cd block consistent).
 rw parameters -trans_local_subst_instance.
 unfold cstr_telescope, app_context, trans_local. now rw map_rev map_app.
Qed.

Lemma template_record_projections_trans ind md id rawmd rawid inst args x kn count npars instance
 (block : trans_minductive_body kn md = Some rawmd)
 (body : trans_one_ind_body kn count npars instance id = Some rawid) :
 map trans (PCUICCumulativitySpec.record_projections ind md id inst args x) =
 template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) (trans x).
Proof.
 unfold record_projections, template_record_projections.
 rw (template_translated_npars _ _ _ block) (template_translated_projections _ _ _ _ _ _ body).
 rw map_mapi mapi_map. apply mapi_ext. reflexivity.
Qed.

Section RecordWalk.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Context {Γ ind md id cd inst args t u rawmd rawid}
 (declared : declared_constructor Σ (ind, 0) md id cd) (record : eta_record id = true)
 (left : typing Σ Γ t (tInd ind inst args)) (right : typing Σ Γ u (tInd ind inst args))
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid).

Local Abbreviation walk x y :=
 (template_compare_telescope (compare (trans_local Γ)) []
   (template_constructor_telescope ind inst rawmd
     (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd))
   (map trans args ++ template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) x)
   (map trans args ++ template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) y)).

Lemma template_record_walk_trans :
 walk (trans t) (trans u) =
 template_compare_telescope (compare (trans_local Γ)) [] (trans_local (List.rev (cstr_telescope ind md cd inst)))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args t))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args u)).
Proof.
 rw (template_constructor_telescope_trans (Σ := Σ) ind md cd rawmd inst block
   (annotated_scrutinee_instance (proj1 declared) left)).
 rw !map_app !(template_record_projections_trans ind md id rawmd rawid inst args _ _ _ _ _ block body).
 reflexivity.
Qed.

Theorem template_record_walk_sound
 (terms : forall Γ A s r t u,
   typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
   compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥)
 (computed : walk (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args) ∥.
Proof.
 rw template_record_walk_trans in computed.
 apply (record_eta_conversion_walk (sq wfΣ) declared record (sq left) (sq right)).
 exact (template_compare_telescope_sound wfΣ compare terms Γ _ _ _
   (record_eta_telescope_wf (sq wfΣ) declared (sq left))
   (record_eta_walk (sq wfΣ) declared record (sq left))
   (record_eta_walk (sq wfΣ) declared record (sq right)) computed).
Qed.

Theorem template_record_walk_complete answer
 (complete : forall Γ A s r t u answer,
   typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
   cumulSpec0 typing Σ Γ Conv t u A ->
   compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true)
 (converted : cumulSpec0 typing Σ Γ Conv t u (tInd ind inst args))
 (computed : walk (trans t) (trans u) = Some answer) : answer = true.
Proof.
 rw template_record_walk_trans in computed.
 destruct (record_eta_conversion_walk_inverse (sq wfΣ) declared record (sq left) (sq right) (sq converted))
   as [related].
 exact (template_compare_telescope_complete wfΣ compare complete Γ _ _ _ answer
   (record_eta_telescope_wf (sq wfΣ) declared (sq left))
   (cumul_ctx_inst_impl related (fun _ _ _ d => d.1)) computed).
Qed.
End RecordWalk.
End TemplateConversionRecordTelescope.

Export TemplateConversionPositive TemplateConversionAgreement TemplateConversionCaseTelescope TemplateConversionCasePositive TemplateConversionSingleton TemplateConversionCaseSimulation TemplateConversionEvaluation TemplateConversionArgumentTypes TemplateConversionGlobalPositive TemplateConversionGlobalAgreement TemplateConversionCaseAgreement TemplateConversionRecursiveAgreement TemplateConversionRecursivePositive TemplateConversionNeutralAgreement TemplateConversionHeadAgreement TemplateConversionNeutralPositive TemplateConversionRecordTelescope.
