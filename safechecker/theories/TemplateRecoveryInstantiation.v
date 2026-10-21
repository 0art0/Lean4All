(* Distributed under the terms of the MIT license. *)
(** Positivity of recovered terms under related simultaneous substitutions. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICClosed PCUICSize PCUICOnFreeVars PCUICSigmaCalculus PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedSpine PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateAnnotationCompleteness TemplateElaborationCompleteness TemplateTypingCompleteness
  TemplateFixpointCompleteness TemplateRecoveryOccurrence TemplateRecoveryVariables
  TemplateRecoveryBinders TemplateRecursiveAliasPositivity TemplateGlobalHeadCompleteness
  PCUICPositivityInstantiation TemplatePositivityOpenStatements PCUICInstantiationSupport PCUICPositivityAnnotations
  TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positive_cstr_arg.

Section Inductives.
Context {cf : checker_flags} (Σ : global_env_ext)
  (recovered : term -> term -> Type).

Lemma instantiated_arguments_block_absence kn md i Γ Γ' args args' σ τ
    (subjects : All2 (fun a a' => forall σ τ,
      positive_recovery_substitution Σ recovered kn md i σ τ ->
      no_ind_occ kn (inst σ a) -> no_ind_occ kn (inst τ a')) args args')
    (compatible : positive_recovery_substitution Σ recovered kn md i σ τ)
    (absent : All (no_block_occ kn Γ) (map (inst σ) args))
    (closed : forallb (closedn #|Γ'|) (map (inst τ) args')) :
  All (no_block_occ kn Γ') (map (inst τ) args').
Proof.
  induction subjects in absent, closed |- *; cbn in *; [constructor|].
  depelim absent. move/andP: closed=> [head_closed tail_closed].
  constructor; [|exact (IHsubjects absent tail_closed)].
  unfold no_block_occ in *. move/andP: i0=> [_ occurrence].
  apply/andP; split; [exact head_closed|exact (r σ τ compatible occurrence)].
Qed.

Lemma instantiation_transport_inductive kn md i ind u args args'
    (subjects : All2 (fun a a' => forall σ τ,
      positive_recovery_substitution Σ recovered kn md i σ τ ->
      no_ind_occ kn (inst σ a) -> no_ind_occ kn (inst τ a')) args args')
    (occurrences : forall σ τ, positive_recovery_substitution Σ recovered kn md i σ τ ->
      no_ind_occ kn (inst σ (tInd ind u args)) ->
      no_ind_occ kn (inst τ (tInd ind u args'))) :
  positivity_instantiation_transport Σ recovered kn md i (tInd ind u args) (tInd ind u args').
Proof.
  intros σ τ compatible. split; [exact (occurrences σ τ compatible)|]. split;
    intros Γ Γ' closed positive; cbn [inst] in positive, closed |- *.
  - move: (positive_arg_ind_inv Σ positive) => {positive} [i0|[idecl [instance [e [a m]]]]].
    + apply pos_arg_closed. unfold no_block_occ in *. move/andP: i0=> [_ occurrence].
      apply/andP; split; [exact closed|exact (occurrences σ τ compatible occurrence)].
    + subst u. apply pos_arg_concl with (idecl := idecl).
      * rw length_map. rw length_map in e. now rw -(All2_length subjects).
      * exact (instantiated_arguments_block_absence kn md i Γ Γ' args args' σ τ
          subjects compatible a closed).
      * exact m.
  - depelim positive. apply pos_concl.
    exact (instantiated_arguments_block_absence kn md i Γ Γ' args args' σ τ
      subjects compatible a closed).
Qed.
End Inductives.

Section Occurrences.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ)
  (kn : kername) (metadata : recovery_telescopes_absent Σ kn).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
 settings.(validation_guard)).

Lemma recovered_instantiation_absence fuel Γ hw t result σ τ
    (found : search fuel Γ hw (trans t) = Some result)
    (values : forall n, no_ind_occ kn (σ n) -> no_ind_occ kn (τ n))
    (source : no_ind_occ kn (inst σ t)) :
  no_ind_occ kn (inst τ result.π1).
Proof.
  assert (original_absent : no_ind_occ kn t) by (eapply no_ind_occ_inst_reflect; exact source).
  assert (recovered_absent : no_ind_occ kn result.π1).
  { eapply (inference_preserves_absence settings.(validation_environment)
      settings.(validation_injectivity) settings.(validation_normalization)
      settings.(validation_comparison_injectivity) settings.(validation_normalizer)
 settings.(validation_guard)
      kn metadata fuel Γ hw (trans t) result found).
    now rw no_ind_occ_trans. }
  pose proof (support := instantiation_absence_support kn t σ source).
  assert (recovered_support : on_free_vars (fun n => no_ind_occ kn (σ n))
      (annotation_skeleton result.π1)).
  { apply inferred_subject_variables. now rw computational_variables_translation. }
  apply support_instantiation_absence; [exact recovered_absent|].
  exact (on_free_vars_impl _ _ _ values recovered_support).
Qed.
End Occurrences.

Lemma nonspine_constructor_impossible {cf : checker_flags} Σ kn md i Γ t σ
    (nonspine : positivity_spine t = false)
    (positive : positive_cstr Σ kn md i Γ (inst σ t)) : False.
Proof.
  destruct t; cbn in nonspine; try discriminate nonspine;
    cbn [inst] in positive; depelim positive.
Qed.

Lemma recovered_assumption_sorting {cf : checker_flags} {Σ Γ na s A}
    (hw : wf_local Σ (Γ ,, vass na s A)) : typing Σ Γ A (tSort s).
Proof.
  pose proof (decl := (All_local_env_tip hw).2).
  destruct decl as [_ [u [typed [equal rel]]]]. cbn in equal. now subst u.
Qed.

Lemma recovered_definition_sorting {cf : checker_flags} {Σ Γ na s b A}
    (hw : wf_local Σ (Γ ,, vdef na s b A)) : typing Σ Γ A (tSort s).
Proof.
  pose proof (decl := (All_local_env_tip hw).2).
  destruct decl as [_ [u [typed [equal rel]]]]. cbn in equal. now subst u.
Qed.

Lemma typed_product_domain {cf : checker_flags} {Σ Γ na sA sB A B T}
    (typed : typing Σ Γ (tProd na sA sB A B) T) : typing Σ Γ A (tSort sA).
Proof.
  pose proof (decl := annotated_prod_decl typed).
  destruct decl as [_ [u [sorted [equal rel]]]]. cbn in equal. now subst u.
Qed.

Lemma typed_product_body {cf : checker_flags} {Σ Γ na sA sB A B T}
    (typed : typing Σ Γ (tProd na sA sB A B) T) :
  typing Σ (Γ ,, vass na sA A) B (tSort sB).
Proof. depind typed; eauto. Qed.

Lemma typed_inductive_data {cf : checker_flags} {Σ Γ ind u args T}
    (typed : typing Σ Γ (tInd ind u args) T) :
  {declared_block & {declared_body &
    declared_inductive Σ ind declared_block declared_body *
    (consistent_instance_ext Σ declared_block.(ind_universes) u *
     ctx_inst (typing Σ) Γ args (List.rev (ind_telescope declared_block declared_body u)))}}.
Proof. depind typed; eauto 8. Qed.

Section Recovery.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ)
  (kn : kername) (md : mutual_inductive_body) (i : nat)
  (metadata : recovery_telescopes_absent Σ kn)
  (recursive_compatibility : annotation_recursive_compatibility (Σ := Σ))
  (nonspine_values : RecoveredNonspineArgumentStatement Σ settings kn md i).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
 settings.(validation_guard)).

Lemma recovered_nonspine_transport fuel Γ hw t result
    (nonspine : positivity_spine t = false)
    (found : search fuel Γ hw (trans t) = Some result)
    (recovered : recovered_value_pair settings t result.π1) :
  positivity_instantiation_transport Σ (recovered_value_pair settings) kn md i t result.π1.
Proof.
  intros σ τ compatible.
  pose proof (absent := recovered_instantiation_absence settings kn metadata
    fuel Γ hw t result σ τ found (fun n =>
        (positive_recovery_substitution_values Σ _ kn md i _ _ compatible n).1)).
  split; [exact absent|]. split; intros Δ Δ' closed positive.
  - exact (nonspine_values t result.π1 σ τ nonspine recovered compatible Δ Δ' closed positive).
  - exfalso. exact (nonspine_constructor_impossible Σ kn md i Δ t σ nonspine positive).
Qed.

Definition uniform_positivity_transport Γ t : Type :=
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw result,
    search fuel Γ' hw (trans t) = Some result ->
    positivity_instantiation_transport Σ (recovered_value_pair settings) kn md i t result.π1).

Lemma uniform_nonspine_positivity Γ t T
    (typed : typing Σ Γ t T) (nonspine : positivity_spine t = false) :
  uniform_positivity_transport Γ t.
Proof.
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [bound complete].
  exists bound. intros fuel enough Γ' contexts hw result found.
  destruct (complete fuel enough Γ' contexts hw) as [other [other_found compared]].
  rw found in other_found. injection other_found as same. subst other.
  eapply recovered_nonspine_transport; [exact nonspine|exact found|].
  exact (recovered_pair settings Γ Γ' T fuel hw t result typed contexts found compared).
Qed.

Lemma recovered_let_provenance fuel Γ hw na rawvalue rawA rawbody result
    (found : search (S fuel) Γ hw (Ast.tLetIn na rawvalue rawA rawbody) = Some result) :
  {domain : inferred_term (Σ := Σ) Γ rawA &
    (search fuel Γ hw rawA = Some domain) *
    {value : inferred_term (Σ := Σ) Γ rawvalue &
    (search fuel Γ hw rawvalue = Some value) *
    {A : term & {s : sort & (A = domain.π1) *
    {hwbody : ∥ wf_local Σ (Γ ,, vdef na s value.π1 A) ∥ &
    {body : inferred_term (Σ := Σ) (Γ ,, vdef na s value.π1 A) rawbody &
      (search fuel (Γ ,, vdef na s value.π1 A) hwbody rawbody = Some body) *
      {cache : term & result.π1 = tLetIn na s value.π1 A body.π1 cache}}}}}}}.

Proof.
  cbn [infer_template] in found.
  destruct (search fuel Γ hw rawA) as [inferredA|] eqn:domain_found; [|discriminate found].
  destruct (expose_sort (sq settings.(validation_environment))
    settings.(validation_normalizer) inferredA)
    as [[A [s hpA]]|] eqn:domain_sorted; [|discriminate found].
  pose proof (sameA := expose_sort_retains_subject settings.(validation_environment) settings.(validation_normalizer)
 inferredA (existT _ A (existT _ s hpA)) domain_sorted).
  destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance)); [|discriminate found].
  destruct (search fuel Γ hw rawvalue) as [value|] eqn:value_found; [|discriminate found].
  destruct (check_inferred (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
    settings.(validation_normalizer)
    (map_squash fst hpA) value) as [[b hpb]|] eqn:value_checked; [|discriminate found].
  pose proof (retained := check_inferred_retains_subject settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (map_squash fst hpA) value (existT _ b hpb) value_checked).
  cbn in retained. subst b.
  match type of found with
  | context [search fuel ?extended ?extended_wf rawbody] =>
    destruct (search fuel extended extended_wf rawbody) as [[body [B hpbody]]|] eqn:body_found;
      [exists inferredA; split; [reflexivity|]; exists value; split; [reflexivity|];
        exists A, s; split; [exact sameA|]; exists extended_wf,
        (existT _ body (existT _ B hpbody))|]
  end; [|discriminate found].
  destruct (computed_assigned_sort (sq settings.(validation_environment)) settings.(validation_normalizer)
 (map_squash fst hpbody)) as [[sB hB]|]; [|discriminate found].
  destruct (normalize_cache_products (sq settings.(validation_environment))
    (sq settings.(validation_injectivity)) settings.(validation_normalizer) (size B)
 _ B sB hB) as [cache cert].
  injection found as same. subst result. split; [exact body_found|]. exists cache. reflexivity.
Qed.

Lemma uniform_inductive_positivity Γ ind u args T
    (typed : typing Σ Γ (tInd ind u args) T) :
  uniform_positivity_transport Γ (tInd ind u args).
Proof.
  destruct (typed_inductive_data typed)
    as [declared_block [declared_body [declared [instance arguments]]]].
  assert (children : ctx_inst (fun Γ t A => typing Σ Γ t A *
      typed_erasure_reconstruction Σ Γ t A) Γ args
      (List.rev (ind_telescope declared_block declared_body u))).
  { eapply ctx_inst_impl; [exact arguments|]. intros t A ht. split; [exact ht|].
    intros config compatible. exact (typed_erasure_inference_complete config compatible ht). }
  destruct (erased_arguments_complete children settings recursive_compatibility) as [bound ready].
  exists (S bound). intros fuel enough Γ' contexts hw result found.
  destruct fuel as [|fuel]; [lia|].
  assert (typed_arguments : ∥ ctx_inst (typing Σ) Γ' args
      (List.rev (ind_telescope declared_block declared_body u)) ∥).
  { exact (sq3 (fun c g a => ctx_inst_cumul_ctx (wfΣ := settings.(validation_environment)) a
      (conv_ctx_cumul_ctx c) g) contexts hw (sq arguments)). }
  destruct (saturated_inductive_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared instance typed_arguments (ready fuel ltac:(lia) Γ' contexts))
    as [saturated [saturated_found compared]].
  assert (public_found : search (S fuel) Γ' hw (trans (tInd ind u args)) = Some saturated).
  { cbn [trans]. destruct (map trans args) as [|raw raws].
    - cbn [Ast.mkApps infer_template]. now rw saturated_found.
    - cbn [Ast.mkApps infer_template]. unfold infer_application.
      cbn [when_verified Ast.isApp]. rw saturated_found.
      destruct saturated as [t [A certificates]]. reflexivity. }
  rw public_found in found. injection found as same. subst result.
  destruct (saturated_inductive_application_shape settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared saturated saturated_found)
    as [recovered [[shape inputs] subjects]].
  assert (argument_transport : All2 (fun a a' => forall σ τ,
      positive_recovery_substitution Σ (recovered_value_pair settings) kn md i σ τ ->
      no_ind_occ kn (inst σ a) -> no_ind_occ kn (inst τ a')) args recovered).
  { eapply All2_impl; [exact (All2_map_left_inv subjects)|].
    intros arg arg' [inferred [inferred_found retained]] σ τ compatible.
    rw -retained. exact (recovered_instantiation_absence settings kn metadata fuel Γ' hw
      arg inferred σ τ inferred_found (fun n =>
        (positive_recovery_substitution_values Σ _ kn md i _ _ compatible n).1)). }
  pose proof (occurrences := recovered_instantiation_absence settings kn metadata
    (S fuel) Γ' hw (tInd ind u args) saturated).
  rw shape. apply instantiation_transport_inductive; [exact argument_transport|].
  intros σ τ compatible. rw -shape.
  exact (occurrences σ τ public_found (fun n =>
        (positive_recovery_substitution_values Σ _ kn md i _ _ compatible n).1)).
Qed.

Lemma uniform_product_positivity Γ na sA sB A B T
    (typed : typing Σ Γ (tProd na sA sB A B) T)
    (domains : uniform_positivity_transport Γ A)
    (bodies : uniform_positivity_transport (Γ ,, vass na sA A) B) :
  uniform_positivity_transport Γ (tProd na sA sB A B).
Proof.
  destruct domains as [domain_bound domain_transport].
  destruct bodies as [body_bound body_transport].
  destruct (typed_erasure_inference_complete settings recursive_compatibility
    (typed_product_domain typed)) as [agreement_bound agreements].
  exists (S (Nat.max agreement_bound (Nat.max domain_bound body_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (recovered_product_shape settings fuel Γ' hw na (trans A) (trans B) result found)
    as [domain [domain_found [A' [sA' [hwB [body [body_found [sameA [sB' shape]]]]]]]]].
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  assert (sorted : ∥ typing Σ Γ' A' (tSort sA') ∥).
  { destruct hwB as [hwB]. exact (sq (recovered_assumption_sorting hwB)). }
  assert (body_contexts : ∥ conv_ctx Σ (Γ' ,, vass na sA' A') (Γ ,, vass na sA A) ∥).
  { destruct contexts as [contexts]. destruct agreement as [agreement]. destruct sorted as [sorted].
    rw -sameA in agreement. apply sq.
    exact (recovered_assumption_context settings.(validation_environment)
      settings.(validation_injectivity) settings.(validation_normalization) contexts agreement sorted). }
  rw shape. apply instantiation_transport_product.
  - rw sameA. exact (domain_transport fuel ltac:(lia) Γ' contexts hw domain domain_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwB body body_found).
Qed.

Lemma uniform_let_positivity Γ na s b A body cache T
    (typed : typing Σ Γ (tLetIn na s b A body cache) T)
    (values : uniform_positivity_transport Γ b)
    (bodies : uniform_positivity_transport (Γ ,, vdef na s b A) body) :
  uniform_positivity_transport Γ (tLetIn na s b A body cache).
Proof.
  destruct values as [value_bound value_transport].
  destruct bodies as [body_bound body_transport].
  destruct (annotated_let_body typed) as [decl body_typed].
  destruct decl as [b_typed [u [A_typed [equal rel]]]]. cbn in equal. subst u.
  destruct (typed_erasure_inference_complete settings recursive_compatibility A_typed)
    as [domain_bound domains].
  destruct (typed_erasure_inference_complete settings recursive_compatibility b_typed)
    as [value_agreement_bound agreements].
  exists (S (Nat.max domain_bound (Nat.max value_agreement_bound (Nat.max value_bound body_bound)))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (recovered_let_provenance fuel Γ' hw na (trans b) (trans A) (trans body) result found)
    as [domain [domain_found [value [value_found [A' [s' [sameA
      [hwbody [recovered [body_found [cache' shape]]]]]]]]]]].
  destruct (domains fuel ltac:(lia) Γ' contexts hw) as [other [other_found domain_agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found value_agreement]].
  rw value_found in other_found. injection other_found as same. subst other.
  assert (sorted : ∥ typing Σ Γ' A' (tSort s') ∥).
  { destruct hwbody as [hwbody]. exact (sq (recovered_definition_sorting hwbody)). }
  assert (body_contexts : ∥ conv_ctx Σ
    (Γ' ,, vdef na s' value.π1 A') (Γ ,, vdef na s b A) ∥).
  { destruct contexts as [contexts]. destruct domain_agreement as [domain_agreement].
    destruct value_agreement as [value_agreement]. destruct sorted as [sorted].
    rw -sameA in domain_agreement. apply sq.
    exact (recovered_definition_context settings.(validation_environment)
      settings.(validation_injectivity) settings.(validation_normalization)
      contexts domain_agreement value_agreement sorted). }
  rw shape. apply instantiation_transport_let.
  - exact (recovered_pair settings Γ Γ' _ fuel hw b value
      b_typed contexts value_found value_agreement).
  - exact (value_transport fuel ltac:(lia) Γ' contexts hw value value_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwbody recovered body_found).
  - intros σ τ compatible. rw sameA.
    exact (recovered_instantiation_absence settings kn metadata fuel Γ' hw A domain σ τ
      domain_found (fun n =>
        (positive_recovery_substitution_values Σ _ kn md i _ _ compatible n).1)).
Qed.

Theorem typed_recovery_uniform_positivity t :
  forall Γ T, typing Σ Γ t T -> uniform_positivity_transport Γ t.
Proof.
  induction t using term_forall_list_ind; intros Γ T typed.
  all: try solve [eapply uniform_nonspine_positivity; [exact typed|reflexivity]].
  - exists 0. intros fuel enough Γ' contexts hw result found.
    rw (inferred_reference_subject settings fuel Γ' hw n result found).
    apply instantiation_transport_reference.
  - eapply uniform_product_positivity; [exact typed| |].
    + eapply IHt1. exact (typed_product_domain typed).
    + eapply IHt2. exact (typed_product_body typed).
  - destruct (annotated_let_body typed) as [decl body_typed].
    destruct decl as [value_typed type_info].
    eapply uniform_let_positivity; [exact typed| |].
    + eapply IHt1. exact value_typed.
    + eapply IHt3. exact body_typed.
  - eapply uniform_inductive_positivity. exact typed.
Qed.

(** Subject to [nonspine_values], the same bound works for every context
    converted to the source context. *)
Theorem constructor_recovery_uniform_positive Γ t T
    (typed : typing Σ Γ t T) (positive : positive_cstr Σ kn md i Γ t) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Σ) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing Σ Γ' Conv t result.π1 T ∥ * positive_cstr Σ kn md i Γ' result.π1)}).
Proof.
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [inference_bound inferences].
  destruct (typed_recovery_uniform_positivity t Γ T typed) as [positive_bound positives].
  exists (Nat.max inference_bound positive_bound). intros fuel enough Γ' contexts hw.
  destruct (inferences fuel ltac:(lia) Γ' contexts hw) as [result [found compared]].
  exists result. split; [exact found|]. split; [exact compared|].
  pose proof (transport := positives fuel ltac:(lia) Γ' contexts hw result found).
  pose proof (transfer := (transport ids ids (prs_ids Σ (recovered_value_pair settings) kn md i)).2.2).
  rw !subst_ids in transfer. exact (transfer Γ Γ' (recovered_subject_closed settings Γ' _ result) positive).
Qed.

Theorem argument_recovery_uniform_positive Γ t T
    (typed : typing Σ Γ t T) (positive : positive_cstr_arg Σ kn md Γ t) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Σ) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing Σ Γ' Conv t result.π1 T ∥ * positive_cstr_arg Σ kn md Γ' result.π1)}).
Proof.
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [inference_bound inferences].
  destruct (typed_recovery_uniform_positivity t Γ T typed) as [positive_bound positives].
  exists (Nat.max inference_bound positive_bound). intros fuel enough Γ' contexts hw.
  destruct (inferences fuel ltac:(lia) Γ' contexts hw) as [result [found compared]].
  exists result. split; [exact found|]. split; [exact compared|].
  pose proof (transport := positives fuel ltac:(lia) Γ' contexts hw result found).
  pose proof (transfer := (transport ids ids (prs_ids Σ (recovered_value_pair settings) kn md i)).2.1).
  rw !subst_ids in transfer. exact (transfer Γ Γ' (recovered_subject_closed settings Γ' _ result) positive).
Qed.

End Recovery.
