(* Distributed under the terms of the MIT license. *)
(** Declared argument telescopes for direct neutral comparison. *)
(* Distributed under the terms of the MIT license. *)
(** Typed origins for the mutually recursive Template evaluator and reader. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.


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

From MetaRocq.PCUIC Require Import PCUICSubstCongr.
From MetaRocq.SafeChecker Require Import TemplateConversionPositive.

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
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_declared_arguments_accepts args : forall Γ C other,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 template_compare_argument_spine head sort_of compare (trans_local Γ) (trans C)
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
   pose proof (domain := conv_boundary_vass_typ (inversion_tProd sortedH).1).
   rw -erasedA in computed.
   destruct (sort_of (trans_local Γ) (trans A)) as [read_sa|] eqn:read_domain; [|discriminate].
   destruct (sorts _ _ _ _ domain read_domain) as [domain_read].
   destruct (compare (trans_local Γ) (trans A) read_sa (trans a) (trans b))
     as [accepted|] eqn:compared; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (terms _ _ _ _ _ domain_read typed_a typed_b compared) as [arguments].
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
