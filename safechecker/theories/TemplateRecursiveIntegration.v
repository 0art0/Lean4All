(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of Template recovery with recursive blocks *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICWfUniverses PCUICCtxInst
  PCUICConversionBoundary PCUICGlobalEnv PCUICContextSubst PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete
  PCUICComputationalNormalSound PCUICAlphaCase PCUICNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICRenameTyp PCUICContextConversionTyp PCUICWeakeningTyp PCUICSubstCongr PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation PCUICSubslet PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional TemplateAnnotationSearch
  TemplateCaseTyping TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness
  TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness TemplateCaseCompleteness
  TemplateProjectionCompleteness TemplateFixpointCompleteness TemplateCaseIntegration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The supported Template syntax includes recursive blocks, projections,
    cases, global heads, casts, binders and application spines. *)
Fixpoint recursive_fragment (raw : Ast.term) : bool :=
  match raw with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
  | Ast.tCast t _ A => recursive_fragment t && recursive_fragment A
  | Ast.tProd _ A B | Ast.tLambda _ A B => recursive_fragment A && recursive_fragment B
  | Ast.tLetIn _ value A body => recursive_fragment value && recursive_fragment A && recursive_fragment body
  | Ast.tApp head args => recursive_fragment head && List.forallb recursive_fragment args
  | Ast.tFix ds _ | Ast.tCoFix ds _ =>
      List.forallb (fun d => recursive_fragment d.(TemplateBasicAst.dtype) &&
        recursive_fragment d.(TemplateBasicAst.dbody)) ds
  | Ast.tProj _ c => recursive_fragment c
  | Ast.tCase _ p c brs =>
      List.forallb recursive_fragment p.(Ast.pparams) && recursive_fragment p.(Ast.preturn) &&
      recursive_fragment c && List.forallb (fun br => recursive_fragment br.(Ast.bbody)) brs
  | _ => false
  end.

Lemma recursive_application_inputs rawf rawa :
  recursive_fragment (Ast.mkApps rawf [rawa]) = true ->
  recursive_fragment rawf = true /\ recursive_fragment rawa = true.
Proof.
  destruct rawf; cbn [Ast.mkApps recursive_fragment]; rw ?List.forallb_app;
    cbn; repeat rw andb_true_iff; intuition congruence.
Qed.

Section RecursiveFragment.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ)).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).
Local Abbreviation uniform_args :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).

Definition recursive_fragment_reconstruction (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t A | ej_check Γ raw t A =>
      recursive_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t A
  | ej_sort Γ raw t s =>
      recursive_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tSort s)
  | ej_product Γ raw t na sA sB A B =>
      recursive_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tProd na sA sB A B)
  | ej_inductive Γ raw t ind u args =>
      recursive_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tInd ind u args)
  | ej_arguments Γ raws args Δ =>
      List.forallb recursive_fragment raws = true -> ∥ wf_local Σ Γ ∥ ->
        uniform_args Γ raws args
  | ej_mfix Γ Ξ raws ds =>
      List.forallb (fun d => recursive_fragment d.(TemplateBasicAst.dtype) &&
        recursive_fragment d.(TemplateBasicAst.dbody)) raws = true ->
      ∥ wf_local Σ Γ ∥ -> ∥ wf_local Σ (Γ ,,, Ξ) ∥ ->
      All2 (uniform_recursive_input wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards Γ Ξ) raws ds
  | ej_branches Γ ci p ps md id ptm n cds raws brs =>
      List.forallb (fun br => recursive_fragment br.(Ast.bbody)) raws = true ->
      ∥ wf_local Σ Γ ∥ -> ps = p.(psort) ->
      ptm = case_motive (case_predicate_context ci.(ci_ind) md id p) p ->
      Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd) n cds ->
      {inputs & (map input_constructor inputs = cds) *
        ((map input_raw_branch inputs = raws) *
         ((map input_reference_branch inputs = brs) *
          Alli (uniform_case_branch_input wfΣ hInj hNorm hComparison normalize conversion_budget
            head_fuel guards Γ ci md id p) n inputs))}
  | _ => unit
  end.

(** Mutual induction on annotation recovery supplies the uniform hypotheses
    for both the outer case step and its branch walk. *)
Theorem annotation_recursive_fragment_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  recursive_fragment_reconstruction j.
Proof.
  induction derivation; cbn [recursive_fragment_reconstruction recursive_fragment] in *;
    try exact tt; try (intros fragment hw; discriminate fragment).
  - intros fragment hw. now apply uniform_reconstruction_Rel.
  - intros fragment hw. now apply uniform_reconstruction_Sort.
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment codomain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hw_body := cons_abs_sq (sq wfΣ) hw hA e).
    refine (uniform_reconstruction_Prod wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards e _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [domain_fragment body_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hw_body := cons_abs_sq (sq wfΣ) hw hA e).
    refine (uniform_reconstruction_Lambda wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards e
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation3 hw_body) _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [head_fragment body_fragment].
    apply andb_true_iff in head_fragment as [value_fragment domain_fragment].
    pose proof (hA := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (hvalue := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation2 hw).
    pose proof (hw_body := cons_def_sq (sq wfΣ) hw hA e hvalue).
    refine (uniform_reconstruction_LetIn wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards e
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation4 hw_body) _ _ _);
      [now apply IHderivation1|now apply IHderivation2|now apply IHderivation3].
  - intros fragment hw. destruct (recursive_application_inputs rawf rawa fragment)
      as [head_fragment argument_fragment].
    pose proof (typed_head := map_squash (fun q => q.1.1)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation1 hw)).
    refine (uniform_reconstruction_general_App wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards hw
      (annotation_application_shape wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation1)
      (annotation_function_head wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation1 na sA sB A B typed_head hw) _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. apply andb_true_iff in fragment as [term_fragment type_fragment].
    refine (uniform_reconstruction_Cast wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel reads guards _ _);
      [now apply IHderivation1|now apply IHderivation2].
  - intros fragment hw. now apply uniform_reconstruction_Const.
  - intros fragment hw.
    refine (uniform_reconstruction_Ind wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel reads guards d c
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation hw)
      _).
    apply IHderivation; [|exact hw]. destruct rawargs; cbn in fragment |- *; exact fragment.
  - intros fragment hw.
    refine (uniform_reconstruction_Construct wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation hw)
      _).
    apply IHderivation; [|exact hw]. destruct rawargs; cbn in fragment |- *; exact fragment.
  - intros fragment hw.
    pose proof (scrutineeTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (projectionType := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation3 hw).
    eapply (uniform_reconstruction_Proj wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel reads guards); try eassumption.
    now apply IHderivation1.
  - intros fragment hw.
    exact (annotation_inductive_eta_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c derivation1 derivation2 derivation3 hw).
  - intros fragment hw.
    exact (annotation_constructor_eta_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c derivation1 derivation2 derivation3 hw).
  - intros fragment hw.
    apply andb_true_iff in fragment as [predicate_scrutinee_fragment branch_fragment].
    apply andb_true_iff in predicate_scrutinee_fragment as [predicate_fragment scrutinee_fragment].
    apply andb_true_iff in predicate_fragment as [parameter_fragment return_fragment].
    pose proof (parameterTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (predicateWf := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation2 hw).
    pose proof (returnTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation3 predicateWf).
    pose proof (scrutineeTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation4 hw).
    pose proof (argumentTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation5 hw).
    pose proof (branchTyping := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation6 hw).
    match goal with constraints : case_annotation_constraints _ _ _ _ _ _ |- _ =>
      pose proof (indices_equal := recovery_case_indices _ _ _ _ _ _ constraints);
      pose proof (sort_equal := recovery_case_sort _ _ _ _ _ _ constraints)
    end.
    subst indices ps.
    assert (constructors : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd) 0 id.(ind_ctors)).
    { apply forall_nth_error_Alli. intros i cd lookup. split; [exact d|exact lookup]. }
    destruct (IHderivation6 branch_fragment hw eq_refl eq_refl constructors)
      as [inputs [ctor_list [raw_list [reference_list branch_complete]]]].
    rw -raw_list -reference_list.
    rw -reference_list in branchTyping.
    match goal with branchesWf : wf_branches id brs |- _ => rw -reference_list in branchesWf end.
    eapply (uniform_reconstruction_Case wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel reads guards); try eassumption.
    + (* the side conditions are recovered propositionally *)
      pose proof (pw := predicateWf). destruct pw as [predicateWf0].
      pose proof (at0 := argumentTyping). destruct at0 as [argumentTyping0].
      apply sq.
      match goal with constraints : case_annotation_constraints _ _ _ _ _ _ |- _ =>
        pose proof (shapes := constraints); destruct shapes; constructor; assumption
      end.
    + pose proof (bt := branchTyping). destruct bt as [branchTyping0].
      apply sq. constructor; assumption.
    + now apply IHderivation1.
    + now apply IHderivation3.
    + now apply IHderivation4.
  - intros fragment hw.
    pose proof (hwRecursive := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (block := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
      derivation2 hw hwRecursive).
    assert (typed : ∥ typing Σ Γ (tFix ds n) d.(dtype) ∥).
    { pose proof (blk := block). destruct blk as [[types bodies]].
      pose proof (hwr := hwRecursive). destruct hwr as [hwRecursive0].
      pose proof (ctx := hw). destruct ctx as [hw0]. apply sq.
      eapply type_Fix; eassumption. }
    eapply (@uniform_reconstruction_Recursive cf Σ wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards compatible Fix Γ hw raw ds n d);
      [exact hwRecursive|exact typed|eassumption| |now apply IHderivation2].
    exact (annotation_readback wfΣ hInj hNorm hComparison normalize conversion_budget derivation2).
  - intros fragment hw.
    pose proof (hwRecursive := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
    pose proof (block := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
      derivation2 hw hwRecursive).
    assert (typed : ∥ typing Σ Γ (tCoFix ds n) d.(dtype) ∥).
    { pose proof (blk := block). destruct blk as [[types bodies]].
      pose proof (hwr := hwRecursive). destruct hwr as [hwRecursive0].
      pose proof (ctx := hw). destruct ctx as [hw0]. apply sq.
      eapply type_CoFix; eassumption. }
    eapply (@uniform_reconstruction_Recursive cf Σ wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards compatible CoFix Γ hw raw ds n d);
      [exact hwRecursive|exact typed|eassumption| |now apply IHderivation2].
    exact (annotation_readback wfΣ hInj hNorm hComparison normalize conversion_budget derivation2).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    exact (transport_reduced_type (sq wfΣ) (sq hInj)
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget
        derivation hw) (sq w)).
  - intros fragment hw. eapply uniform_reconstruction_retype; [now apply IHderivation|].
    pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison normalize
      conversion_budget derivation hw).
    destruct rec as [rec0].
    pose proof (conv := (isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      conversion_budget normalize (sq hinferred) (sq hexpected)
      (TemplateBidirectional.sort_sorting wfΣ hinferred)).1 e).
    destruct conv as [conv0]. apply sq.
    eapply type_Cumul; [exact rec0|exact hexpected|exact conv0].
  - intros supported hw. exists 0. intros fuel enough Γ' contexts. constructor.
  - intros supported hw. cbn in supported. apply andb_true_iff in supported as [head_supported tail_supported].
    destruct (IHderivation1 head_supported hw) as [head_bound head_complete].
    destruct (IHderivation2 tail_supported hw) as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound). intros fuel enough Γ' contexts.
    constructor.
    + intro hwΓ'. destruct (head_complete fuel ltac:(lia) Γ' contexts hwΓ')
        as [result [found compared]].
      exists result. split; [exact found|].
      pose proof (cmp := compared). destruct cmp as [cmp0]. apply sq. now exists A.
    + exact (tail_complete fuel ltac:(lia) Γ' contexts).
  - intros supported hw. exact (IHderivation supported hw).
  - intros supported hw hwRecursive. constructor.
  - intros supported hw hwRecursive.
    cbn in supported. apply andb_true_iff in supported as [head_supported tail_supported].
    apply andb_true_iff in head_supported as [type_supported body_supported].
    constructor; [|now apply IHderivation4].
    unfold uniform_recursive_input. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; [now apply IHderivation1|now apply IHderivation3].
  - intros supported hw ps_equal motive_equal ctors. exists []. repeat split; constructor.
  - intros supported hw ps_equal motive_equal ctors.
    cbn in supported. apply andb_true_iff in supported as [body_supported tail_supported].
    depelim ctors.
    destruct (IHderivation4 tail_supported hw ps_equal motive_equal ctors)
      as [inputs [ctor_list [raw_list [reference_list branch_complete]]]].
    exists ({| input_constructor := cd; input_raw_branch := rb; input_reference_branch := br |} :: inputs).
    cbn. repeat split; try congruence.
    constructor; [|exact branch_complete].
    split.
    + split; [assumption|]. split; assumption.
    + pose proof (branchWf := annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw).
      split.
      * subst ps ptm. exact (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation3 branchWf).
      * subst ptm. now apply IHderivation2.
Qed.

Theorem infer_recursive_fragment_complete {Γ raw t A}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A)) (supported : recursive_fragment raw = true)
    (hwΓ : ∥ wf_local Σ Γ ∥) :
  eventually (fun fuel =>
    {result & (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel Γ hwΓ raw = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_recursive_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  exact (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ).
Qed.

Theorem check_recursive_fragment_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_check Γ raw t A)) (supported : recursive_fragment raw = true)
    (hwΓ : ∥ wf_local Σ Γ ∥) (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result & (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_recursive_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ)
    as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel reads expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects]. unfold check_template. now rw found.
Qed.

Lemma recursive_mkApps_supported raw args :
  recursive_fragment raw = true -> List.forallb recursive_fragment args = true ->
  recursive_fragment (Ast.mkApps raw args) = true.
Proof.
  intros head arguments. destruct args as [|arg args]; [exact head|].
  destruct raw; cbn [Ast.mkApps recursive_fragment] in head |- *;
    try (apply andb_true_iff; split; assumption).
  apply andb_true_iff in head as [function inputs].
  rw List.forallb_app. apply andb_true_iff. split; [exact function|].
  apply andb_true_iff. split; assumption.
Qed.

Definition annotation_supported (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer _ raw _ _ | ej_check _ raw _ _ | ej_sort _ raw _ _
  | ej_product _ raw _ _ _ _ _ _ | ej_inductive _ raw _ _ _ _ => recursive_fragment raw = true
  | ej_arguments _ raws _ _ => List.forallb recursive_fragment raws = true
  | ej_mfix _ _ raws _ => List.forallb (fun d => recursive_fragment d.(TemplateBasicAst.dtype) &&
      recursive_fragment d.(TemplateBasicAst.dbody)) raws = true
  | ej_branches _ _ _ _ _ _ _ _ _ raws _ =>
      List.forallb (fun br => recursive_fragment br.(Ast.bbody)) raws = true
  | ej_context _ _ => unit
  end.

Ltac solve_recursive_support :=
  first [reflexivity | assumption | apply andb_true_iff; split; solve_recursive_support].

Theorem annotation_derivation_supported {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  annotation_supported j.
Proof.
  induction derivation; cbn [annotation_supported recursive_fragment] in *;
    try exact tt; try solve_recursive_support.
  - apply recursive_mkApps_supported; [exact IHderivation1|]. cbn. now rw IHderivation2.
  - apply recursive_mkApps_supported; [reflexivity|exact IHderivation].
  - apply recursive_mkApps_supported; [reflexivity|exact IHderivation].
Qed.

(** Every syntax form admitted by annotation derivations is supported, so the
    public completeness statements need no separate syntax restriction. *)
Theorem infer_annotation_complete {Γ raw t A}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A)) (hwΓ : ∥ wf_local Σ Γ ∥) :
  eventually (fun fuel =>
    {result & (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel Γ hwΓ raw = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof. exact (infer_recursive_fragment_complete derivation (annotation_derivation_supported derivation) hwΓ). Qed.

Theorem check_annotation_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_check Γ raw t A)) (hwΓ : ∥ wf_local Σ Γ ∥)
    (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result & (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof. exact (check_recursive_fragment_complete derivation (annotation_derivation_supported derivation) hwΓ expected). Qed.

(** Cofixpoint recovery from a mutually annotated block.  The recursive context
    and block derivations also cover recursive occurrences inside the bodies. *)
Theorem infer_cofixpoint_complete {Γ raw ds n d}
    (context : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_context Γ (fix_context ds)))
    (definitions : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_mfix Γ (fix_context ds) raw ds))
    (productive : cofix_guard Σ Γ ds) (selected : nth_error ds n = Some d)
    (wellformed : wf_cofixpoint Σ ds) (hwΓ : ∥ wf_local Σ Γ ∥) :
  eventually (fun fuel =>
    {result & (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel Γ hwΓ (Ast.tCoFix raw n) = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv (tCoFix ds n) result.π1 d.(dtype) ∥}).
Proof.
  apply infer_annotation_complete.
  eapply annotate_CoFix; eassumption.
Qed.

(** The recovered cofixpoint can also be checked at its declared type. *)
Theorem check_cofixpoint_complete {Γ raw ds n d s}
    (context : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_context Γ (fix_context ds)))
    (definitions : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_mfix Γ (fix_context ds) raw ds))
    (productive : cofix_guard Σ Γ ds) (selected : nth_error ds n = Some d)
    (wellformed : wf_cofixpoint Σ ds) (hwΓ : ∥ wf_local Σ Γ ∥)
    (expected : ∥ typing Σ Γ d.(dtype) (tSort s) ∥) :
  eventually (fun fuel =>
    {result & (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel hwΓ (Ast.tCoFix raw n) expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv (tCoFix ds n) result.π1 d.(dtype) ∥}).
Proof.
  destruct (infer_cofixpoint_complete context definitions productive selected wellformed hwΓ)
    as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel reads expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects]. unfold check_template. now rw found.
Qed.

End RecursiveFragment.
