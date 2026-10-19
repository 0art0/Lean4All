(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for direct comparison wrappers and application spines. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.
From MetaRocq.SafeChecker Require Import PCUICFixArgumentRelevance.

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

From MetaRocq.SafeChecker Require Import TemplateConversionReadiness.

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
