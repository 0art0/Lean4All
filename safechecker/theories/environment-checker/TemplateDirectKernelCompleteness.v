From MetaRocq.SafeChecker Require Import TemplateNatStagedContext.
(* Distributed under the terms of the MIT license. *)
(** Exact acceptance on the ordinary-positivity fragment supported by the
    checker: the base worker accepts every well-formed environment of the
    fragment, and the public checker every one that is moreover well formed
    at the uniform criterion. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICUniformParameters
  PCUICPositivityDefault PCUICComparisonPositivity PCUICUniformDeclaration.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateGuardSpecificationCompleteness TemplateDirectKernelEnvironment TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectEnvCheckCompleteness TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateConversionFoundations TemplateDirectCheck TemplateDirectConversionModel TemplateStaged.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.PCUIC Require Import PCUICIndProjCheck.
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateDeclarationUniformityKernel TemplateNestedPositivityLinks TemplateNestedUniformPositivity.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import TemplateDirectDeclarationCheckCompleteness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_declaration_ordinary_positivity univs retro ds kn d : Type :=
  match d with
  | ConstantDecl _ => unit
  | InductiveDecl md => direct_ordinary_positivity
      (mk_global_env univs ds retro, md.(ind_universes)) kn md
  end.

Fixpoint direct_declarations_ordinary_positivity univs retro ds : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: ds =>
      direct_declarations_ordinary_positivity univs retro ds *
      direct_declaration_ordinary_positivity univs retro ds kn d
  end.

Definition direct_environment_ordinary_positivity (Σ : global_env) :=
  direct_declarations_ordinary_positivity Σ.(universes) Σ.(retroknowledge) Σ.(declarations).

Section BaseComplete.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_base_kernel_declaration_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (ordinary : direct_declaration_ordinary_positivity univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
    univs retro decls kn raw ↦ Some raw.
Proof.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl d).
  { destruct d as [cd|md]; cbn in erased.
    - injection erased as <-. reflexivity.
    - destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
      injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). rw freshb.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl d) : global_env_ext).
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hprefix).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guardCorrect Σ _ wfΣ prefix) as guarded.
  pose proof (complete Σ _ wfΣ prefix) as completeGuard.
  pose (baseline_settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guarded completeGuard).
  pose (settings := arithmetic_complete_settings baseline_settings translated).
  destruct d as [cd|md].
  - cbn in erased. injection erased as <-. cbn [raw_universes_decl].
    destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
    2: { assert (shapes : forallb (fun tag => direct_primitive_shape tag (trans_constant_body cd)) (tag :: tags) = true).
         { apply forallb_forall. intros tag' hin. rw -registered in hin.
           apply (proj1 (direct_registered_tags_spec _ _ _)) in hin.
           exact (direct_primitive_shape_complete _ _ kn wfΣ hNorm hInj tag' (hinv tag' cd hin eq_refl) valid). }
         rw shapes. apply hasdef_ret. }
    have forward : direct_forward_translation settings.
    { intros kn' d' look.
      destruct (template_lookup_translated_some ds decls kn' d' translated look) as [rd [erased' found]].
      exists rd. split; [exact erased'|exact found]. }
    destruct (direct_arithmetic_constant_check_complete settings translated forward kn cd valid) as [view computed].
    try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). eapply direct_bind_some; [exact computed|].
    change (p_ret (Some (Ast.Env.ConstantDecl
      (direct_constant_view_shared decls (direct_instanceb (global_ext_levels Σ) Σ) (trans_constant_body cd)))) ↦
      Some (Ast.Env.ConstantDecl (trans_constant_body cd))).
    rw direct_constant_view_shared_eq view. apply hasdef_ret.
  - cbn in erased. destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn [raw_universes_decl].
    assert (res : direct_inductive_resources guard) by (constructor; assumption).
    pose proof (checked := TemplateDirectInductiveCorrectness.direct_inductive_complete guard res complete (hretroW := retroknowledge_wellformed_of_env Σ hprefix)
      Σ decls wfΣ translated kn md rawmd eq_refl fresh universesValid valid ordinary body).
    eapply direct_bind_some; [exact checked|apply hasdef_ret].
Qed.

Theorem direct_base_kernel_declarations_complete ds raws
    (valid : on_global_decls (lift_typing typing) univs retro ds)
    (ordinary : direct_declarations_ordinary_positivity univs retro ds)
    (erased : trans_global_decls ds = Some raws)
    (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
      d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
  :
  direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
    univs retro raws ↦ Some raws.
Proof.
  induction valid as [|ds kn d formed ih valid] in raws, ordinary, erased, hretro |- *.
  - cbn in erased. injection erased as <-. apply hasdef_ret.
  - destruct ordinary as [ordinaryTail ordinaryHere].
    change (match option_map (fun d => (kn,d)) (trans_global_decl kn d), trans_global_decls ds with
      Some kd, Some ds => Some (kd :: ds) | _, _ => None end = Some raws) in erased.
    destruct (trans_global_decl kn d) as [raw|] eqn:decl,
      (trans_global_decls ds) as [rest|] eqn:tail; try discriminate.
    injection erased as <-. cbn [direct_global_declarations].
    eapply direct_bind_some; [exact (ih _ ordinaryTail eq_refl (fun kn' d' hin => hretro kn' d' (or_intror hin)))|].
    eapply direct_bind_some; [|apply hasdef_ret].
    eapply direct_base_kernel_declaration_complete; try eassumption.
    all: first [exact (hretro kn d (or_introl eq_refl))|exact (retroknowledge_wellformed_env_of_decls _ _ _ (fun kn' d' hin => hretro kn' d' (or_intror hin)))].
Qed.
End BaseComplete.

Theorem direct_base_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  direct_base_kernel_environment use_sprop guard raw ↦ Some raw.
Proof.
  pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). clear hretro.
  destruct Σ as [univs ds retro]. cbn [declarations retroknowledge] in hdecls.
  change (option_map (fun decls => {| Ast.Env.universes := univs; Ast.Env.declarations := decls;
    Ast.Env.retroknowledge := retro |}) (trans_global_decls ds) = Some raw) in erased.
  destruct (trans_global_decls ds) as [decls|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_base_kernel_environment, direct_global_environment. cbn.
  destruct (on_global_univs_dec univs) as [universes|bad]; [|exact (False_rect _ (bad (unbox valid.1)))].
  eapply direct_bind_some.
  - exact (direct_base_kernel_declarations_complete guard resources complete univs retro (unbox valid.1) ds decls valid.2 ordinary translated hdecls).
  - apply hasdef_ret.
Qed.


(** ** The public checker

    A block well formed at the uniform criterion passes the
    uniform-parameter check. *)
Lemma declaration_uniform_constructors_accept declarations environment kn md i constructors
    (bounded : Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars) = true)
    (accept : forall cd, In cd constructors ->
      declaration_uniform_constructor declarations environment kn md i cd ↦ true) :
  declaration_uniform_constructors declarations environment kn md i constructors ↦ true.
Proof.
  induction constructors as [|head rest ih]; cbn [declaration_uniform_constructors].
  - rw bounded. apply hasdef_ret.
  - eapply hasdef_bind; [exact (accept head (or_introl eq_refl))|].
    exact (ih (fun cd member => accept cd (or_intror member))).
Qed.

Lemma declaration_uniform_bodies_accept declarations environment kn md start bodies
    (bounded : Nat.leb md.(Ast.Env.ind_npars_rec) md.(Ast.Env.ind_npars) = true)
    (accept : forall i body, nth_error bodies i = Some body -> forall cd, In cd body.(Ast.Env.ind_ctors) ->
      declaration_uniform_constructor declarations environment kn md (start + i)%nat cd ↦ true) :
  declaration_uniform_bodies declarations environment kn md start bodies ↦ true.
Proof.
  induction bodies as [|head rest ih] in start, accept |- *; cbn [declaration_uniform_bodies].
  - apply hasdef_ret.
  - eapply hasdef_bind.
    + apply declaration_uniform_constructors_accept; [exact bounded|].
      intros cd member. specialize (accept 0 head eq_refl cd member). now rw Nat.add_0_r in accept.
    + apply ih. intros i body member cd present.
      specialize (accept (S i) body member cd present).
      replace (start + S i)%nat with (S start + i)%nat in accept by lia. exact accept.
Qed.

Section CheckedComplete.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (Σ : global_env) prefix_decls kn md raw
  (prefix : trans_global_decls Σ.(PCUICEnvironment.declarations) = Some prefix_decls)
  (block : trans_minductive_body kn md = Some raw)
  (count : context_assumptions md.(ind_params) = md.(ind_npars)).
Let stagedΣ := arities_env (Σ, md.(ind_universes)) kn md.
Context (formed : wf stagedΣ) {hretroW : RetroknowledgeWellformed stagedΣ}
  (injectivity : DeepTypeCtorInjStatement stagedΣ) (normalization : TypingCertificates.DeepNormalizationIn stagedΣ)
  (comparison : DeclarativeComparisonInjectivity stagedΣ).

Lemma declaration_checked_block_complete
    (checked : on_inductive (lift_typing typing) (Σ, md.(ind_universes)) kn md)
    (uniform : forall i body, nth_error md.(ind_bodies) i = Some body ->
      forall cd, In cd body.(ind_ctors) ->
      ∥ constructor_uniform (convSpec0 typing) (Σ, md.(ind_universes)) kn md cd.(cstr_type) ∥) :
  declaration_uniform_block prefix_decls (nested_positivity_environment_of Σ) kn raw ↦ true.
Proof.
  pose proof (onNparsRec checked) as bounded.
  assert (bounded' : Nat.leb raw.(Ast.Env.ind_npars_rec) raw.(Ast.Env.ind_npars) = true).
  { unfold trans_minductive_body in block. destruct (map_option_out _); cbn in block; [|discriminate].
    injection block as <-. cbn. now apply Nat.leb_le. }
  unfold declaration_uniform_block. rw bounded'.
  apply declaration_uniform_bodies_accept; [exact bounded'|].
  intros i rawbody member rawcd present. cbn [Nat.add].
  destruct (All2_nth_error_Some_r i rawbody (declaration_uniform_translated_bodies _ _ _ block) member)
    as [body [bodymember [related]]].
  rw (declaration_uniform_translated_constructors _ _ _ _ _ _ related) in present.
  apply in_map_iff in present as [cd [<- present]].
  pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives checked) bodymember) as typed_body.
  cbn in typed_body.
  destruct (All2_In _ _ _ cd present (onConstructors typed_body)) as [[levels constructor]].
  destruct (declaration_checked_constructor_total Σ prefix_decls kn md raw prefix block count formed
    injectivity normalization comparison i body cd levels constructor) as [answer computed].
  destruct (on_ctype constructor) as [_ [s [typed _]]].
  destruct (uniform i body bodymember cd present) as [certificate].
  rw (declaration_uniform_constructor_signature) (completed_mutual_signature_trans _ _ _ block) in computed.
  pose proof (declaration_signature_constructor_complete Σ prefix_decls kn md prefix count formed
    injectivity normalization comparison i cd _ answer typed
    (@exist _ _ body.(ind_sort) (cstr_eq constructor)) certificate bounded computed) as ->.
  rw (declaration_uniform_constructor_signature) (completed_mutual_signature_trans _ _ _ block).
  exact computed.
Qed.
End CheckedComplete.

(** Uniform well-formedness certifies every constructor. *)
Lemma direct_uniform_wf_certificates {cf : checker_flags} {gc : GuardChecker} univs retro ds
    (valid : on_global_decls (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
      (lift_typing typing) univs retro ds) :
  uniform_declaration_certificates univs retro ds.
Proof.
  induction valid as [|ds kn d formed ih data]; [exact I|]. split; [exact ih|].
  destruct d as [c|md]; [exact I|].
  intros i body member cd present.
  pose proof (on_global_decl_d _ _ _ _ _ _ data) as typed. cbn in typed.
  pose proof (Alli_nth_error _ _ _ _ _ _ (onInductives typed) member) as typed_body. cbn in typed_body.
  destruct (All2_In _ _ _ cd present (onConstructors typed_body)) as [[levels constructor]].
  apply sq. exact (snd (on_ctype_positive constructor)).
Qed.

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_declaration_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (ordinary : direct_declaration_ordinary_positivity univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (uniform : direct_uniform_certificate univs retro ds kn d) :
  direct_global_declaration use_sprop (direct_completed_guard guard) (direct_uniform_inductive use_sprop guard)
    univs retro decls kn raw ↦ Some raw.
Proof.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl d).
  { destruct d as [cd|md]; cbn in erased.
    - injection erased as <-. reflexivity.
    - destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
      injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). rw freshb.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl d) : global_env_ext).
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hprefix).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guardCorrect Σ _ wfΣ prefix) as guarded.
  pose proof (complete Σ _ wfΣ prefix) as completeGuard.
  pose (baseline_settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guarded completeGuard).
  pose (settings := arithmetic_complete_settings baseline_settings translated).
  destruct d as [cd|md].
  - cbn in erased. injection erased as <-. cbn [raw_universes_decl].
    destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
    2: { assert (shapes : forallb (fun tag => direct_primitive_shape tag (trans_constant_body cd)) (tag :: tags) = true).
         { apply forallb_forall. intros tag' hin. rw -registered in hin.
           apply (proj1 (direct_registered_tags_spec _ _ _)) in hin.
           exact (direct_primitive_shape_complete _ _ kn wfΣ hNorm hInj tag' (hinv tag' cd hin eq_refl) valid). }
         rw shapes. apply hasdef_ret. }
    have forward : direct_forward_translation settings.
    { intros kn' d' look.
      destruct (template_lookup_translated_some ds decls kn' d' translated look) as [rd [erased' found]].
      exists rd. split; [exact erased'|exact found]. }
    destruct (direct_arithmetic_constant_check_complete settings translated forward kn cd valid) as [view computed].
    try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). eapply direct_bind_some; [exact computed|].
    change (p_ret (Some (Ast.Env.ConstantDecl
      (direct_constant_view_shared decls (direct_instanceb (global_ext_levels Σ) Σ) (trans_constant_body cd)))) ↦
      Some (Ast.Env.ConstantDecl (trans_constant_body cd))).
    rw direct_constant_view_shared_eq view. apply hasdef_ret.
  - cbn in erased. destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn [raw_universes_decl].
    assert (res : direct_inductive_resources guard) by (constructor; assumption).
    pose proof (checked := TemplateDirectInductiveCorrectness.direct_inductive_complete guard res complete (hretroW := retroknowledge_wellformed_of_env Σ hprefix)
      Σ decls wfΣ translated kn md rawmd eq_refl fresh universesValid valid ordinary body).
    eapply direct_bind_some; [|apply hasdef_ret].
    unfold direct_uniform_inductive. eapply direct_bind_some; [exact checked|].
    assert (formed : wf (arities_env (mk_global_env univs ds retro, md.(ind_universes)) kn md))
      by (eapply wf_arities_env; eassumption).
    destruct (injectivity _ formed) as [injective], (normalization _ formed) as [normal],
      (comparison _ formed) as [comparable].
    eapply hasdef_bind; [exact (declaration_checked_block_complete (mk_global_env univs ds retro) decls kn md rawmd translated body
      (onNpars valid) formed (hretroW := ltac:(apply retroknowledge_wellformed_arities_env; exact retroI))
      injective normal comparable valid uniform)|apply hasdef_ret].
Qed.

Theorem direct_kernel_declarations_complete ds raws
    (valid : on_global_decls (lift_typing typing) univs retro ds)
    (ordinary : direct_declarations_ordinary_positivity univs retro ds)
    (certificates : uniform_declaration_certificates univs retro ds)
    (erased : trans_global_decls ds = Some raws)
    (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
      d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
  :
  direct_global_declarations use_sprop (direct_completed_guard guard) (direct_uniform_inductive use_sprop guard)
    univs retro raws ↦ Some raws.
Proof.
  induction valid as [|ds kn d formed ih valid] in raws, ordinary, certificates, erased, hretro |- *.
  - cbn in erased. injection erased as <-. apply hasdef_ret.
  - destruct ordinary as [ordinaryTail ordinaryHere], certificates as [certificatesTail certificatesHere].
    change (match option_map (fun d => (kn,d)) (trans_global_decl kn d), trans_global_decls ds with
      Some kd, Some ds => Some (kd :: ds) | _, _ => None end = Some raws) in erased.
    destruct (trans_global_decl kn d) as [raw|] eqn:decl,
      (trans_global_decls ds) as [rest|] eqn:tail; try discriminate.
    injection erased as <-. cbn [direct_global_declarations].
    eapply direct_bind_some; [exact (ih _ ordinaryTail certificatesTail eq_refl (fun kn' d' hin => hretro kn' d' (or_intror hin)))|].
    eapply direct_bind_some; [|apply hasdef_ret].
    eapply direct_kernel_declaration_complete; try eassumption.
    all: first [exact (hretro kn d (or_introl eq_refl))|(destruct d; exact certificatesHere)|exact (retroknowledge_wellformed_env_of_decls _ _ _ (fun kn' d' hin => hretro kn' d' (or_intror hin)))].
Qed.
End Complete.

(** Completeness of the direct kernel at an arbitrary positivity criterion:
    well-formedness at [pc], ordinary positivity of every inductive, and the
    per-constructor uniformity certificates that the executable uniformity pass
    decides. *)
Theorem direct_kernel_environment_criterion_complete {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  direct_kernel_environment use_sprop guard raw ↦ Some raw.
Proof.
  pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). clear hretro.
  destruct Σ as [univs ds retro]. cbn [declarations retroknowledge universes] in hdecls, certificates.
  change (option_map (fun decls => {| Ast.Env.universes := univs; Ast.Env.declarations := decls;
    Ast.Env.retroknowledge := retro |}) (trans_global_decls ds) = Some raw) in erased.
  destruct (trans_global_decls ds) as [decls|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_kernel_environment, direct_global_environment. cbn.
  destruct (on_global_univs_dec univs) as [universes|bad]; [|exact (False_rect _ (bad (unbox valid.1)))].
  eapply direct_bind_some.
  - exact (direct_kernel_declarations_complete guard resources complete univs retro (unbox valid.1) ds decls valid.2 ordinary certificates translated hdecls).
  - apply hasdef_ret.
Qed.

(** The uniform criterion supplies its own certificates. *)
Theorem direct_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  direct_kernel_environment use_sprop guard raw ↦ Some raw.
Proof.
  pose proof (certificates := direct_uniform_wf_certificates _ _ _ valid.2).
  apply direct_wf_uniform_production in valid.
  exact (direct_kernel_environment_criterion_complete guard resources complete Σ raw valid ordinary certificates erased hretro).
Qed.

Theorem check_template_kernel_environment_criterion_complete {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations}
    (assumptions : direct_kernel_assumptions) Σ raw (valid : wf Σ)
    (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) (certificate : direct_kernel_environment_certificate use_sprop) :
  check_template_kernel_environment use_sprop raw certificate = Some raw.
Proof.
  apply (proj1 (hasdef_equiv _ _ _)).
  exact (direct_kernel_environment_criterion_complete template_recursive_guard (template_guard_resources assumptions)
    (fun Σ ds wfΣ translated => template_guard_complete Σ ds translated wfΣ) Σ raw valid ordinary certificates erased hretro).
Qed.

Theorem check_template_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations}
    (assumptions : direct_kernel_assumptions) Σ raw
    (valid : @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ)
    (ordinary : direct_environment_ordinary_positivity Σ) (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) (certificate : direct_kernel_environment_certificate use_sprop) :
  check_template_kernel_environment use_sprop raw certificate = Some raw.
Proof.
  pose proof (certificates := direct_uniform_wf_certificates _ _ _ valid.2).
  apply direct_wf_uniform_production in valid.
  exact (check_template_kernel_environment_criterion_complete assumptions Σ raw valid ordinary certificates erased hretro certificate).
Qed.
