(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for weak-head comparison steps. *)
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

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive.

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
