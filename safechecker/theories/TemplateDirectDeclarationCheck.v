(* Distributed under the terms of the MIT license. *)
(** * Direct checking of declaration types, contexts, and constants

    Runtime values contain Template syntax and inferred sorts only. Annotated
    declarations are existential witnesses inside the correctness proofs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckRecursive
  TemplateDirectCheckAcceptance TemplateDirectCheckCompleteness TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_context_view declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance (raw : Ast.Env.context) :=
  map (TemplateBasicAst.map_decl (direct_cast_view declarations valid_instance)) raw.

Definition direct_constant_view declarations
    `{signature_backend : direct_signature_backend declarations} valid_instance (raw : Ast.Env.constant_body) : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := direct_cast_view declarations valid_instance raw.(Ast.Env.cst_type);
     Ast.Env.cst_body := option_map (direct_cast_view declarations valid_instance) raw.(Ast.Env.cst_body);
     Ast.Env.cst_universes := raw.(Ast.Env.cst_universes);
     Ast.Env.cst_relevance := raw.(Ast.Env.cst_relevance);
     Ast.Env.cst_quot := raw.(Ast.Env.cst_quot) |}.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations universes}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

(** The declared type is sorted before the optional value is compared. *)
Definition direct_declaration Γ relevance rawA rawb : partial (option sort) :=
  direct_bind (direct_sort declarations universes Γ (infer rawA Γ)) (fun s =>
    if eqb (relevance_of_sort s) relevance then
      match rawb with
      | None => p_ret (Some s)
      | Some b => direct_bind (direct_check declarations universes Γ (infer b Γ) (view rawA))
          (fun _ => p_ret (Some s))
      end
    else p_ret None).

Fixpoint direct_context Γ (raw : Ast.Env.context) : partial (option (list sort)) :=
  match raw with
  | [] => p_ret (Some [])
  | d :: rest => direct_bind (direct_context Γ rest) (fun sorts =>
      direct_bind (direct_declaration (direct_context_view declarations valid_instance rest ++ Γ)
        d.(TemplateBasicAst.decl_name).(binder_relevance) d.(TemplateBasicAst.decl_type)
        d.(TemplateBasicAst.decl_body)) (fun s => p_ret (Some (s :: sorts))))
  end.

(** A quotient constant (TO_REVIEW.md, 1.10) is rejected: its declared type
    must be the schema of its kind, which this checker does not yet decide. *)
Definition direct_constant_declaration (raw : Ast.Env.constant_body) : partial (option sort) :=
  match raw.(Ast.Env.cst_quot) with
  | Some _ => p_ret None
  | None => direct_declaration [] raw.(Ast.Env.cst_relevance) raw.(Ast.Env.cst_type) raw.(Ast.Env.cst_body)
  end.
End Algorithm.

(** The declarations the checker is complete for: no quotient constant. The
    checker still rejects quotient constants because accepting one means
    deciding [on_quot_decl], whose typing half needs a typing derivation of
    the quotient schema; see TO_REVIEW.md, ruling 1.11. *)
Definition quot_free_decl (d : global_decl) : Prop :=
  match d with
  | ConstantDecl c => c.(cst_quot) = None
  | InductiveDecl _ => True
  end.
Definition quot_free (ds : global_declarations) : Prop :=
  Forall (fun kd => quot_free_decl kd.2) ds.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signature_backend : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_constraint_universes Σ)}
  (translated : direct_environment_contract Σ declarations signature_backend)
  (conversion : direct_conversion_contract Σ declarations backend)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).

Definition direct_declaration_spec Γ relevance rawA rawb result : Prop :=
  match result with
  | None => True
  | Some s => ∥ ∑ A b,
      lift_typing typing Σ Γ (Judge b A (Some s) (Some relevance)) *
      (trans A = view rawA) * (option_map trans b = option_map view rawb) ∥
  end.

Lemma direct_declaration_correct Γ (wfΓ : wf_local Σ Γ) relevance rawA rawb :
  exists result, direct_declaration declarations universes valid_sort valid_instance guard
    (trans_local Γ) relevance rawA rawb ↦ result /\ direct_declaration_spec Γ relevance rawA rawb result.
Proof.
  pose proof (correct := template_direct_infer_terms_view_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance sorts instances guard guard_sound).
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ (correct rawA Γ wfΓ))
    as [[s|] [sorted soundA]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  unfold direct_declaration.
  destruct (eqb (relevance_of_sort s) relevance) eqn:rel.
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact sorted|]. rw rel. apply hasdef_ret. }
  destruct soundA as [[A [typedA erasedA]]].
  destruct rawb as [rawb|].
  - destruct (direct_check_correct wfΣ hInj hNorm hComparison translated conversion _ _ _ _ _ typedA (correct rawb Γ wfΓ))
      as [[[]|] [checked soundb]].
    + exists (Some s). split.
      * eapply direct_bind_some; [exact sorted|]. rw rel -erasedA.
        eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct soundb as [[b [typedb erasedb]]]. apply sq. exists A, (Some b).
        split; [split|]; [|exact erasedA|now cbn; rw erasedb].
        split; [exact typedb|]. exists s. split; [exact typedA|].
        split; [reflexivity|]. now apply eqb_eq in rel.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact sorted|]. rw rel -erasedA.
      now apply direct_bind_none.
  - exists (Some s). split.
    + eapply direct_bind_some; [exact sorted|]. rw rel. apply hasdef_ret.
    + apply sq. exists A, None. split; [split|]; [|exact erasedA|reflexivity].
      split; [exact tt|]. exists s. split; [exact typedA|]. split; [reflexivity|]. now apply eqb_eq in rel.
Qed.

Lemma direct_context_correct Γ (wfΓ : wf_local Σ Γ) raw :
  exists result, direct_context declarations universes valid_sort valid_instance guard (trans_local Γ) raw ↦ result /\
    match result with
    | None => True
    | Some ss => ∥ ∑ Δ, wf_local Σ (Γ ,,, Δ) *
        (trans_local Δ = direct_context_view declarations valid_instance raw) * (map decl_sort Δ = ss) ∥
    end.
Proof.
  induction raw as [|[na rawb rawA] raw ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists []. repeat split; try reflexivity; exact wfΓ.
  - destruct ih as [[ss|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[Δ [[wfΔ erasedΔ] sortedΔ]]].
    destruct (direct_declaration_correct (Γ ,,, Δ) wfΔ na.(binder_relevance) rawA rawb)
      as [[s|] [checked typed]].
    + exists (Some (s :: ss)). split.
      * cbn [direct_context]. eapply direct_bind_some; [exact computed|].
        rw -erasedΔ -map_app. eapply direct_bind_some; [exact checked|apply hasdef_ret].
      * destruct typed as [[A [b [[typed erasedA] erasedb]]]]. apply sq.
        exists ({| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |} :: Δ).
        split; [split|].
        -- apply All_local_env_snoc; assumption.
        -- cbn [trans_local direct_context_view map trans_decl TemplateBasicAst.map_decl].
           fold (trans_local Δ). fold (direct_context_view declarations valid_instance raw).
           rw erasedΔ. unfold TemplateBasicAst.map_decl, trans_decl. cbn. now rw erasedA erasedb.
        -- cbn [map decl_sort]. now rw sortedΔ.
    + exists None. split; [|exact I]. cbn [direct_context].
      eapply direct_bind_some; [exact computed|]. rw -erasedΔ -map_app. now apply direct_bind_none.
Qed.

Lemma direct_constant_declaration_correct kn raw :
  exists result, direct_constant_declaration declarations universes valid_sort valid_instance guard raw ↦ result /\
    match result with
    | None => True
    | Some s => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d *
        (trans_constant_body d = direct_constant_view declarations valid_instance raw) ∥
    end.
Proof.
  unfold direct_constant_declaration.
  destruct raw.(Ast.Env.cst_quot) as [k|] eqn:plain.
  { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_declaration_correct [] localenv_nil raw.(Ast.Env.cst_relevance)
    raw.(Ast.Env.cst_type) raw.(Ast.Env.cst_body)) as [result [computed sound]].
  exists result. split; [exact computed|]. destruct result as [s|]; [|exact I].
  destruct sound as [[A [b [[typed erasedA] erasedb]]]]. apply sq.
  exists {| cst_type := A; cst_body := b; cst_universes := raw.(Ast.Env.cst_universes);
    cst_relevance := raw.(Ast.Env.cst_relevance); cst_quot := None |}. split.
  - split; [|exact I].
    destruct typed as [value [r [typeA [equal rel]]]]. cbn in equal, rel. subst r.
    split; [exact value|]. exists s. split; [exact typeA|]. split; [exact I|exact rel].
  - unfold trans_constant_body, direct_constant_view. rw erasedA erasedb. cbn. now rw plain.
Qed.
End Correctness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Instance declaration_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
Local Instance declaration_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).

Lemma direct_declaration_complete Γ relevance A b s
    (typed : lift_typing typing Σ Γ (Judge b A (Some s) (Some relevance))) :
  exists r, direct_declaration declarations universes valid_sort valid_instance guard
    (trans_local Γ) relevance (trans A) (option_map trans b) ↦ Some r /\ compare_sort Σ Conv s r.
Proof.
  destruct typed as [typedb [sa [typedA [equal rel]]]]. cbn in equal, rel. subst sa.
  pose proof (readyA := template_direct_infer_terms_complete settings typedA).
  destruct (direct_sort_accepts settings.(direct_complete_environment) settings.(direct_complete_injectivity) (direct_complete_heads settings)
    settings.(direct_complete_normalization) settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ typedA readyA.2) as [r [sorted [typeAr same]]].
  exists r. split; [|exact same]. unfold direct_declaration.
  eapply direct_bind_some; [exact sorted|].
  rw -(PCUICConversionBoundary.compare_sort_relevance same) rel eqb_refl.
  destruct b as [b|]; [|apply hasdef_ret]. cbn [option_map]. rw readyA.1.
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_check_accepts settings.(direct_complete_environment) settings.(direct_complete_injectivity) (direct_complete_heads settings)
    settings.(direct_complete_normalization) settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ _ typedb typedA (template_direct_infer_terms_complete settings typedb).2).
Qed.

Lemma direct_context_complete Γ Δ (typed : wf_local Σ (Γ ,,, Δ)) :
  direct_context_view declarations valid_instance (trans_local Δ) = trans_local Δ /\
  exists ss, direct_context declarations universes valid_sort valid_instance guard
    (trans_local Γ) (trans_local Δ) ↦ Some ss.
Proof.
  induction Δ as [|[na b A s] Δ ih].
  - split; [reflexivity|exists []; apply hasdef_ret].
  - destruct (All_local_env_tip typed) as [tail decl].
    destruct (ih tail) as [erased [ss computed]].
    destruct (direct_declaration_complete _ _ _ _ _ decl) as [r [checked same]].
    pose proof decl as decl0. destruct decl0 as [typedb [sa [typedA [equal rel]]]].
    cbn in equal, rel. subst sa.
    pose proof (viewA := direct_cast_view_typed_erasure settings typedA).
    assert (viewb : option_map (direct_cast_view declarations valid_instance) (option_map trans b) = option_map trans b).
    { destruct b as [b|]; [|reflexivity]. cbn [option_map].
      now rw (direct_cast_view_typed_erasure settings typedb). }
    split.
    + change (TemplateBasicAst.map_decl (direct_cast_view declarations valid_instance)
        (trans_decl {| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |}) ::
        direct_context_view declarations valid_instance (trans_local Δ) =
        trans_decl {| decl_name := na; decl_body := b; decl_type := A; decl_sort := s |} :: trans_local Δ).
      rw erased. unfold TemplateBasicAst.map_decl, trans_decl. cbn. now rw viewA viewb.
    + exists (r :: ss). cbn [trans_local map direct_context].
      eapply direct_bind_some; [exact computed|]. rw erased -map_app.
      eapply direct_bind_some; [exact checked|apply hasdef_ret].
Qed.

Lemma direct_constant_declaration_complete kn d (plain : quot_free_decl (ConstantDecl d))
    (typed : on_constant_decl (lift_typing typing) Σ kn d) :
  direct_constant_view declarations valid_instance (trans_constant_body d) = trans_constant_body d /\
  exists s, direct_constant_declaration declarations universes valid_sort valid_instance guard (trans_constant_body d) ↦ Some s.
Proof.
  destruct typed as [[body [s [sorted [unused rel]]]] _].
  cbn in plain. unfold direct_constant_declaration.
  change ((trans_constant_body d).(Ast.Env.cst_quot)) with d.(cst_quot). rw plain.
  split.
  - unfold direct_constant_view, trans_constant_body. cbn.
    rw (direct_cast_view_typed_erasure settings sorted).
    destruct d.(cst_body) as [b|]; [|reflexivity]. cbn [option_map].
    now rw (direct_cast_view_typed_erasure settings body).
  - destruct (direct_declaration_complete [] d.(cst_relevance) d.(cst_type) d.(cst_body) s
      (body, (s; (sorted, (conj eq_refl rel))))) as [r [checked same]].
    exists r. exact checked.
Qed.
End Completeness.

(** Total entry points erase their certificates, including the annotated
    context and environment witnesses. *)
Definition direct_declaration_domain {gc : GuardChecker} declarations levels constraints valid_sort guard Γ relevance rawA rawb
    (certificate : direct_guarded_certificate declarations levels constraints valid_sort guard Γ) :
    defined (direct_declaration declarations (template_constraint_universes constraints)
      valid_sort (direct_instanceb levels constraints) guard Γ relevance rawA rawb).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hNorm] [hComparison] [translated]
    lvs agrees sorts guarded [[Δ [wfΔ erased]]]].
  subst Γ levels constraints.
  destruct (direct_declaration_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded Δ wfΔ relevance rawA rawb) as [result [[domain computed] sound]].
  exact domain.
Qed.

Definition check_template_direct_declaration {gc : GuardChecker} declarations levels constraints valid_sort guard Γ relevance rawA rawb
    (certificate : direct_guarded_certificate declarations levels constraints valid_sort guard Γ) : option sort :=
  value (direct_declaration declarations (template_constraint_universes constraints)
    valid_sort (direct_instanceb levels constraints) guard Γ relevance rawA rawb)
    (direct_declaration_domain declarations levels constraints valid_sort guard Γ relevance rawA rawb certificate).

Definition direct_context_domain {gc : GuardChecker} declarations levels constraints valid_sort guard Γ raw
    (certificate : direct_guarded_certificate declarations levels constraints valid_sort guard Γ) :
    defined (direct_context declarations (template_constraint_universes constraints)
      valid_sort (direct_instanceb levels constraints) guard Γ raw).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hNorm] [hComparison] [translated]
    lvs agrees sorts guarded [[Δ [wfΔ erased]]]].
  subst Γ levels constraints.
  destruct (direct_context_correct wfΣ hInj hNorm hComparison
    (completed_direct_environment_contract wfΣ declarations translated)
    (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded Δ wfΔ raw) as [result [[domain computed] sound]].
  exact domain.
Qed.

Definition check_template_direct_context {gc : GuardChecker} declarations levels constraints valid_sort guard Γ raw
    (certificate : direct_guarded_certificate declarations levels constraints valid_sort guard Γ) : option (list sort) :=
  value (direct_context declarations (template_constraint_universes constraints)
    valid_sort (direct_instanceb levels constraints) guard Γ raw)
    (direct_context_domain declarations levels constraints valid_sort guard Γ raw certificate).
