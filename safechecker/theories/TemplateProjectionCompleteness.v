(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of projection annotation recovery *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary PCUICGlobalEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete PCUICAlphaCase PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  TemplateElaborationCompleteness TemplateCaseCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ProjectionCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : annotation_normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Let reads := read_type_sort_total wfΣ hInj hNorm normalize head_fuel.
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).

(** Records with projections have no indices: their saturated inductive
    telescope consists precisely of their parameters. *)
Lemma projection_parameter_telescope {p md id cd pd}
    (declared : declared_projection Σ p md id cd pd) u :
  ind_telescope md id u = subst_instance u md.(ind_params).
Proof.
  destruct (on_declared_projection declared) as [[_ _] [[[_ projections] _] _]].
  pose proof (empty := on_projs_noidx _ _ _ _ _ _ projections).
  apply length_zero_iff_nil in empty. unfold ind_telescope. now rw empty.
Qed.

(** The executable checker retains the scrutinee's inferred parameters and
    instance; projection congruence compares them with the source annotations. *)
Theorem uniform_reconstruction_Proj Γ (hwΓ : ∥ wf_local Σ Γ ∥) p rawc c u args s md id cd pd
    (declared : declared_projection Σ p md id cd pd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (hc : ∥ typing Σ Γ c (tInd p.(proj_ind) u args) ∥)
    (length : #|args| = md.(ind_npars))
    (hT : ∥ typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s) ∥)
    (sorts : compare_sort Σ Conv pd.(proj_sort)@[u] s)
    (complete : uniform Γ rawc c (tInd p.(proj_ind) u args)) :
  uniform Γ (Ast.tProj p rawc) (tProj p u args s c)
    (subst0 (c :: List.rev args) pd.(proj_type)@[u]).
Proof.
  destruct complete as [bound ready]. exists (S bound).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  pose proof (hcΓ' := sq3 (fun c0 g h =>
    context_conversion_typing (wfΣ := wfΣ) c0 g h) contexts hwΓ' hc).
  pose proof (hTΓ' := sq3 (fun c0 g h =>
    context_conversion_typing (wfΣ := wfΣ) c0 g h) contexts hwΓ' hT).
  destruct (ready fuel ltac:(lia) Γ' contexts hwΓ') as [scrutinee [found compared]].
  pose proof (lookup := declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_projection_lookup_gen in lookup.
  change (lookup_projection Σ p = Some (md, id, cd, pd)) in lookup.
  pose proof (npars := proj2 (proj2 declared)).
  unfold inference_agreement. cbn [infer_template]. unfold infer_projection.
  eapply from_some_complete; [exact lookup|]. intro lookup_certificate.
  cbn -[Nat.eq_dec instance_dec check_argument_certificates].
  match goal with
  | |- context [match ?test with left _ => _ | right _ => _ end] =>
    destruct test as [nparsChecked|invalid]; [|contradiction]
  end.
  rw found. destruct scrutinee as [c' [I hpf]]. cbn in compared |- *.
  destruct (exposure_of_reader (sq wfΣ) (sq hInj) normalize reads Γ' I
    (is_type_of_typing (sq wfΣ) (map_squash fst hpf))) as [[head exposed] head_found].
  pose proof (head_agreement := reconstructed_inductive_head wfΣ hInj normalize head_fuel
    (existT _ c' (existT _ I hpf)) compared head exposed head_found).
  cbn in head_found. rw head_found.
  (* the head is data: the certificates only say which inductive it is *)
  assert (shape : match head with tInd _ _ _ => true | _ => false end = true).
  { destruct head_agreement as [[u0 [args0 [md0 [id0 [same rest]]]]]].
    rw same. reflexivity. }
  destruct head as [n0|i0|ev l0|s0|na0 sA0 sB0 A0 B0|na0 sA0 sB0 A0 B0 t0
    |na0 sB0 b0 B0 t0 T0|na0 sA0 sB0 A0 B0 f0 a0|k0 ui0|ind' u' args'
    |ind0 n0 ui0 args0|ci0 p0 c0 brs0|p0 ui0 params0 s0 c0|mfix0 idx0
    |mfix0 idx0|prim0];
    try discriminate shape.
  (* everything the certificates say about the exposed head, as propositions *)
  assert (facts : (ind' = p.(proj_ind)) /\
    consistent_instance_ext Σ md.(ind_universes) u' /\
    #|args'| = md.(ind_npars) /\
    cmp_universe_instance (compare_universe Σ Conv) u u' /\
    ∥ cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
      Γ' args args' (List.rev (subst_instance u md.(ind_params))) ∥).
  { destruct head_agreement
      as [[u0 [args0 [md0 [id0 [same [declared0 [cu0 [cu0' [instances arguments]]]]]]]]]].
    injection same as e1 e2 e3. subst u0 args0.
    assert (declarations : md0 = md /\ id0 = id).
    { exact (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ)
          (proj1 (proj1 declared)))
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
    destruct declarations as [-> ->].
    pose proof (sizes := All2_length (cumul_ctx_inst_All2 arguments)).
    rw (projection_parameter_telescope declared u) in arguments.
    split; [congruence|].
    split; [exact cu0'|].
    split; [lia|].
    split; [exact instances|exact (sq arguments)]. }
  destruct facts as [same_ind [instance' [length' [instances arguments']]]].
  subst ind'. cbn -[Classes.eq_dec].
  destruct (computable_eq_dec p.(proj_ind) p.(proj_ind)) as [same|different]; [|contradiction].
  assert (identity : same = eq_refl) by (apply UIP_dec; exact Classes.eq_dec).
  subst same. cbn -[instance_dec check_argument_certificates].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u') as [valid|invalid];
    [|contradiction].
  destruct (Nat.eq_dec #|args'| md.(ind_npars)) as [count|invalid]; [|contradiction].
  cbn -[check_argument_certificates argument_certificates].
  match goal with
  | |- context [argument_certificates _ ?cert] =>
    destruct (argument_certificates_complete wfΣ cert) as [certificates reading]
  end.
  rw reading.
  assert (walked : ∥ ctx_inst (typing Σ) Γ' args'
    (List.rev (subst_instance u' md.(ind_params))) ∥).
  { pose proof (ht := hpf). destruct ht as [[hc'0 readc]].
    pose proof (ex := exposed). destruct ex as [[red normal]].
    pose proof (newScrutinee := transport_reduced_type_cert wfΣ hInj hc'0 red).
    destruct (annotated_typing_boundary (wfΣ := wfΣ) newScrutinee) as [hs hTyped].
    pose proof (walk := TemplateAnnotationSearch.typed_inductive_arguments wfΣ
      (proj1 (proj1 declared)) hTyped).
    rw (projection_parameter_telescope declared u') in walk. exact (sq walk). }
  match goal with
  | |- context [check_argument_certificates _ _ _ _ _ _ _ _ _ _ ?telescope ?hwTel _ ?known] =>
    destruct (answers (check_argument_certificates_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel Γ' hwΓ' telescope args' walked
      #|telescope| ltac:(reflexivity) hwTel known)) as [checkedArguments accepted]
  end.
  rw List.length_rev in accepted. rw accepted.
  eexists. split; [reflexivity|].
  (* the projection's conversion, read from the certificates *)
  pose proof (ctx := hwΓ'). destruct ctx as [hwΓ'0].
  pose proof (ht := hpf). destruct ht as [[hc'0 readc]].
  pose proof (ex := exposed). destruct ex as [[red normal]].
  pose proof (args0 := arguments'). destruct args0 as [arguments0].
  pose proof (hTc := hTΓ'). destruct hTc as [hTΓ'0].
  pose proof (chk := checkedArguments). destruct chk as [checkedArguments0].
  pose proof (cmp := compared). destruct cmp as [compared0].
  apply sq.
  assert (newScrutinee : typing Σ Γ' c' (tInd p.(proj_ind) u' args'))
    by exact (transport_reduced_type_cert wfΣ hInj hc'0 red).
  pose proof (newType := declared_projection_sorting (wfΣ := wfΣ) declared newScrutinee
    length' checkedArguments0).
  assert (annotationSorts : compare_sort Σ Conv s pd.(proj_sort)@[u']).
  { eapply compare_sort_trans; [symmetry; exact sorts|].
    apply (compare_sort_substu _ Conv). exact instances. }
  eapply cumul_Proj; try eassumption.
  exact (typing_wf_sort wfΣ newType).
Qed.
End ProjectionCompleteness.
