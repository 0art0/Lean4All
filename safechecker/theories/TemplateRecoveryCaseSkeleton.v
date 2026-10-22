(* Distributed under the terms of the MIT license. *)
(** Computational structure of recovered matches. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping
  PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICCumulativitySpec PCUICCases
  PCUICCtxInst PCUICGlobalEnv PCUICConversionBoundary PCUICContextSubst PCUICEquality PCUICUnivSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp PCUICRenameTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  PCUICEqualityDec TemplateMetadataCompleteness TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness TemplateGlobalApplicationCompleteness TemplateGlobalHeadCompleteness
  TemplateCaseCompleteness TemplateCaseTyping TemplateFixpointCompleteness TemplateRecursiveTyping TemplateRecoveryOccurrence TemplateRecoverySkeleton
  PCUICPositivityAnnotations PCUICPositivitySkeleton.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition recovery_branch_skeleton (br : branch term) : branch term :=
  {| bcontext := erased_context br.(bcontext); bbody := annotation_skeleton br.(bbody) |}.

Lemma erased_context_names Γ Δ (names : map decl_name Γ = map decl_name Δ) :
  erased_context Γ = erased_context Δ.
Proof.
  pose proof (same := f_equal (map (fun na => vass na Sort.type0 (tSort Sort.type0))) names).
  rw !map_map_compose in same. exact same.
Qed.

Lemma branch_context_conversion_from_parameters {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ind k md id cd u params params' cache}
    (hwΓ : wf_local Σ Γ) (declared : declared_constructor Σ (ind, k) md id cd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (cached : eq_context_upto_names cache (cstr_branch_context ind md cd))
    (parameters : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ params params'
      (List.rev (subst_instance u md.(ind_params))))
    (hw : wf_local Σ (Γ ,,, inst_case_context params u cache))
    (hw' : wf_local Σ (Γ ,,, inst_case_context params' u cache)) :
  conv_ctx Σ (Γ ,,, inst_case_context params u cache)
    (Γ ,,, inst_case_context params' u cache).
Proof.
  pose proof (declaration := (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ (proj1 declared) instance).1).
  unfold ind_telescope in declaration. rw subst_instance_app_ctx app_context_assoc in declaration.
  pose proof (hwParams := (All_local_env_app_inv declaration).1).
  destruct (cumul_ctx_inst_subslet (wfΣ := wfΣ) hwParams parameters)
    as [right [s [s' [sub [sub' substitutions]]]]].
  assert (count : context_assumptions md.(ind_params) = #|params|).
  { pose proof (length := context_subst_assumptions_length sub).
    now rw context_assumptions_subst_instance in length. }
  assert (count' : context_assumptions md.(ind_params) = #|params'|).
  { pose proof (length := context_subst_assumptions_length sub').
    now rw context_assumptions_subst_instance in length. }
  exact (alpha_branch_ctx_cc_names (wfΣ := wfΣ) hwΓ declared instance instance
    ltac:(apply cmp_universe_instance_refl; intro z; reflexivity)
    count count' sub sub' substitutions cached cached hw hw').
Qed.

Record recovery_case_source {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    Γ ci (p : predicate term) c brs := {
  case_source_block : mutual_inductive_body;
  case_source_body : one_inductive_body;
  case_source_sort : sort;
  case_source_indices : list term;
  case_source_declared : declared_inductive Σ ci.(ci_ind) case_source_block case_source_body;
  case_source_scrutinee : typing Σ Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ case_source_indices));
  case_source_return : typing Σ (Γ ,,, case_predicate_context ci.(ci_ind)
    case_source_block case_source_body p) p.(preturn) (tSort case_source_sort);
  case_source_conditions : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p case_source_sort case_source_block case_source_body case_source_indices
    (case_predicate_context ci.(ci_ind) case_source_block case_source_body p);
  case_source_branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing
    Σ Γ ci p case_source_sort case_source_block case_source_body
    (case_motive (case_predicate_context ci.(ci_ind) case_source_block case_source_body p) p) brs
}.

Arguments case_source_block {cf gc Σ Γ ci p c brs} _.
Arguments case_source_body {cf gc Σ Γ ci p c brs} _.
Arguments case_source_sort {cf gc Σ Γ ci p c brs} _.
Arguments case_source_indices {cf gc Σ Γ ci p c brs} _.
Arguments case_source_declared {cf gc Σ Γ ci p c brs} _.
Arguments case_source_scrutinee {cf gc Σ Γ ci p c brs} _.
Arguments case_source_return {cf gc Σ Γ ci p c brs} _.
Arguments case_source_conditions {cf gc Σ Γ ci p c brs} _.
Arguments case_source_branches {cf gc Σ Γ ci p c brs} _.

Lemma typed_case_source {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ ci p c brs T}
    (typed : typing Σ Γ (tCase ci p c brs) T) : recovery_case_source (Σ := Σ) Γ ci p c brs.
Proof. depind typed; eauto 12 using Build_recovery_case_source. Qed.

Section Subjects.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition recovered_branch_subject Γ (ci : case_info) md (p : predicate term)
    (cd : constructor_body) (source : branch term) : Type :=
  forall (cache : context), map decl_name cache = map decl_name source.(bcontext) -> forall hw,
    forall result, infer (Γ ,,, case_branch_context ci.(ci_ind) md p
      (map decl_name cache) cd) hw (trans source.(bbody)) = Some result ->
    same_computational_annotations source.(bbody) result.π1.

Lemma recover_typed_branches_skeleton Γ hw ci md id p ptm i cds source certificates sort_branches result
    (subjects : All2i (fun i cd br => recovered_branch_subject Γ ci md p cd br) i cds source)
    (found : recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw ci md id p ptm i cds (map trans_branch source)
      certificates sort_branches = Some result) :
  map recovery_branch_skeleton source = map recovery_branch_skeleton result.π1.
Proof.
  induction subjects as [i|i cd br cds source subject subjects ih]
    in certificates, result, found |- *.
  - cbn [recover_typed_branches] in found. injection found as equal. subst result. reflexivity.
  - destruct br as [cache body].
    cbn [List.map trans_branch recover_typed_branches Ast.bcontext Ast.bbody bcontext bbody] in found.
    destruct (split_case_certificates cd cds certificates) as [rule rest_rules].
    match type of found with
    | context [computable_eq_dec ?names ?names'] =>
      destruct (computable_eq_dec names names') as [same_names|]; [|discriminate found]
    end.
    match type of found with
    | context [context_names_dec ?Γ ?Δ] =>
      destruct (context_names_dec Γ Δ) as [cached|]; [|discriminate found]
    end.
    match type of found with
    | context [sort_branches i cd ?branch ?cert ?hwbranch] =>
      destruct (sort_branches i cd branch cert hwbranch); [|discriminate found]
    end.
    match type of found with
    | context [infer ?Γ ?hw (trans body)] =>
      destruct (infer Γ hw (trans body)) as [[recovered [A typed]]|] eqn:body_found;
        [pose proof (same_body := subject _ (eq_sym same_names) hw
          (existT _ recovered (existT _ A typed)) body_found)|]
    end; [|discriminate found].
    match type of found with
    | context [check_metadata_inferred ?a ?b ?c ?d ?e ?cert ?inferred] =>
      destruct (check_metadata_inferred a b c d e cert inferred); [|discriminate found]
    end.
    match type of found with
    | context [recover_typed_branches _ _ _ _ _ _ Γ hw ci md id p ptm (S i) cds
        (map trans_branch source) rest_rules ?sorter] =>
      destruct (recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
        normalize infer Γ hw ci md id p ptm (S i) cds (map trans_branch source)
        rest_rules sorter) as [[branches certificate]|] eqn:tail_found;
        [pose proof (tail := ih rest_rules _ tail_found)|discriminate found]
    end.
    injection found as equal. subst result. cbn.
    f_equal; [|exact tail].
    unfold same_computational_annotations in same_body.
    unfold recovery_branch_skeleton. cbn in same_body |- *.
    f_equal; [|exact same_body].
    apply erased_context_names. exact same_names.
Qed.
Lemma actual_argument_comparisons Γ hw args args' tel
    (typed : ctx_inst (typing Σ) Γ args tel)
    (ready : All2 (argument_inference_agreement infer Γ) (map trans args) args)
    (actual : All2 (inferred_argument_subject infer Γ hw) (map trans args) args') :
  ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel ∥.
Proof.
  pose proof (inputs := All2_map_left_inv ready).
  pose proof (outputs := All2_map_left_inv actual). clear ready actual.
  induction typed as [|na s A a args tel typed rest ih|na s b A args tel rest ih]
    in args', inputs, outputs |- *.
  - depelim outputs. apply sq. constructor.
  - depelim inputs. depelim outputs.
    assert (tail : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args l' (subst_telescope [a] 0 tel) ∥).
    { eapply ih; eassumption. }
    match goal with
    | input : argument_inference_agreement _ _ _ _,
      output : inferred_argument_subject _ _ _ _ _ |- _ =>
      destruct (input hw) as [inferred [inferred_found compared]];
      destruct output as [other [other_found retained]];
      rw other_found in inferred_found; injection inferred_found as equal; subst inferred
    end.
    destruct tail as [tail]. destruct compared as [[U compared]]. apply sq.
    rw -retained. constructor; [|exact tail].
    pose proof (retyped := reconstructed_subject_retype wfΣ compared typed).
    exact (retyped, (cumul_typing wfΣ _ Conv _ _ _ retyped)).
  - assert (tail : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' (subst_telescope [b] 0 tel) ∥).
    { eapply ih; eassumption. }
    destruct tail as [tail]. apply sq. now constructor.
Qed.

Lemma infer_case_skeleton Γ hw ci source_p source_c source_brs md id result
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (scrutinees : forall inferred, infer Γ hw (trans source_c) = Some inferred ->
      same_computational_annotations source_c inferred.π1)
    (parameters : forall params,
      All2 (inferred_argument_subject infer Γ hw) (map trans source_p.(pparams)) params ->
      map annotation_skeleton source_p.(pparams) = map annotation_skeleton params)
    (returns : forall params,
      All2 (inferred_argument_subject infer Γ hw) (map trans source_p.(pparams)) params ->
      forall (cache : context), map decl_name cache = map decl_name source_p.(pcontext) ->
      forall hwReturn inferred,
      infer (Γ ,,, case_predicate_context_gen ci.(ci_ind) md id params source_p.(puinst)
        (map decl_name cache)) hwReturn (trans source_p.(preturn)) = Some inferred ->
      same_computational_annotations source_p.(preturn) inferred.π1)
    (branches : forall params,
      All2 (inferred_argument_subject infer Γ hw) (map trans source_p.(pparams)) params ->
      forall p, p.(puinst) = source_p.(puinst) -> p.(pparams) = params ->
      All2i (fun i cd br => recovered_branch_subject Γ ci md p cd br)
        0 id.(ind_ctors) source_brs)
    (found : infer_case (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw ci
      {| Ast.puinst := source_p.(puinst); Ast.pparams := map trans source_p.(pparams);
         Ast.pcontext := map decl_name source_p.(pcontext); Ast.preturn := trans source_p.(preturn);
         Ast.pinvert := Some (map trans source_p.(pindices)) |}
      (trans source_c) (map trans_branch source_brs) = Some result) :
  same_computational_annotations (tCase ci source_p source_c source_brs) result.π1.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_inductive_lookup_gen in lookup.
  unfold infer_case in found.
  destruct (from_some_result _ _ _ found) as [[md' id'] [looked accepted]].
  change (lookup_inductive Σ ci.(ci_ind) = Some (md, id)) in lookup.
  pose proof (same := eq_trans (eq_sym lookup) looked).
  injection same as same_md same_id. subst md' id'.
  cbn [Ast.puinst Ast.pparams Ast.pcontext Ast.preturn] in accepted.
  destruct (infer Γ hw (trans source_c)) as [[c [I hc]]|] eqn:c_found; [|discriminate accepted].
  pose proof (same_c := scrutinees (existT _ c (existT _ I hc)) eq_refl).
  destruct (expose_type_head normalize Γ I
    (is_type_of_typing (sq wfΣ) (map_squash fst hc))) as [[head exposed]|];
    [|discriminate accepted].
  destruct head; try discriminate accepted.
  match type of accepted with
  | context [computable_eq_dec ?i ?j] =>
    destruct (computable_eq_dec i j); [|discriminate accepted]
  end.
  match type of accepted with context [argument_certificates ?w ?typed] =>
    destruct (argument_certificates w typed); [|discriminate accepted]
  end.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) source_p.(puinst));
    [|discriminate accepted].
  match type of accepted with
  | context [walk_arguments _ _ _ _ _ _ ?depth ?Γ ?hw ?tel ?hwt ?raws] =>
    destruct (walk_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer depth Γ hw tel hwt raws) as [[params certificate]|] eqn:params_found;
      [pose proof (actual_params := walk_arguments_subjects wfΣ hInj hNorm hComparison
        normalize infer depth Γ hw tel hwt raws (existT _ params certificate) params_found)|]
  end; [|discriminate accepted].
  pose proof (same_params := parameters params actual_params).
  set (cache := map2 set_binder_name (map decl_name source_p.(pcontext))
    (ind_predicate_context ci.(ci_ind) md id)) in accepted.
  destruct (computable_eq_dec (map decl_name source_p.(pcontext)) (map decl_name cache))
    as [names|]; [|discriminate accepted].
  destruct (context_names_dec cache (ind_predicate_context ci.(ci_ind) md id));
    [|discriminate accepted].
  match type of accepted with
  | context [certify_predicate_context ?a ?b ?c ?d ?e ?Γ ?hw ?ind ?md ?id ?u ?params ?cache
      ?decl ?inst ?typed ?names] =>
    destruct (certify_predicate_context a b c d e Γ hw ind md id u params cache
      decl inst typed names) as [hwReturn|]; [|discriminate accepted]
  end.
  match type of accepted with
  | context [infer ?Γ ?hw (trans (preturn source_p))] =>
    destruct (infer Γ hw (trans source_p.(preturn))) as [inferredReturn|] eqn:return_found;
      [pose proof (same_return := returns params actual_params cache (eq_sym names)
        hw inferredReturn return_found)|]
  end; [|discriminate accepted].
  destruct (expose_sort (sq wfΣ) normalize inferredReturn) as [[ret [ps hret]]|]
    eqn:return_sorted; [|discriminate accepted].
  pose proof (retained := expose_sort_retains_subject wfΣ normalize inferredReturn
    (existT _ ret (existT _ ps hret)) return_sorted).
  cbn in retained. rw -retained in same_return.
  repeat match type of accepted with
  | context [check_case_shape ?ci ?p ?md ?id] =>
    destruct (check_case_shape ci p md id); [|discriminate accepted]
  | context [argument_certificates ?w ?typed] =>
    destruct (argument_certificates w typed); [|discriminate accepted]
  | context [check_argument_certificates ?a ?b ?c ?d ?e ?depth ?Γ ?hw ?tel ?hwt ?args ?cert] =>
    destruct (check_argument_certificates a b c d e depth Γ hw tel hwt args cert);
      [|discriminate accepted]
  | context [check_metadata_inferred ?a ?b ?c ?d ?e ?cert ?inferred] =>
    destruct (check_metadata_inferred a b c d e cert inferred); [|discriminate accepted]
  end.
  match type of accepted with
  | context [recover_typed_branches _ _ _ _ _ _ _ _ ?ci ?md ?id ?p ?ptm ?i ?cds ?raws ?certs ?sorter] =>
    destruct (recover_typed_branches (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw ci md id p ptm i cds raws certs sorter)
      as [[out out_certificate]|] eqn:branches_found;
      [pose proof (same_branches := recover_typed_branches_skeleton Γ hw ci md id p ptm i cds
        source_brs certs sorter (existT _ out out_certificate)
        (branches params actual_params p eq_refl eq_refl) branches_found)|]
  end; [|discriminate accepted].
  match type of accepted with context [decide_reflected ?decision] =>
    destruct (decide_reflected decision); [|discriminate accepted]
  end.
  injection accepted as equal. subst result.
  unfold same_computational_annotations in same_c, same_return |- *. cbn.
  f_equal; [|exact same_c|exact same_branches].
  f_equal; try assumption. apply erased_context_names. exact names.
Qed.
End Subjects.

Lemma eventually_all2i {X Y} (P : nat -> X -> Y -> nat -> Type) i xs ys :
  All2i (fun i x y => eventually (P i x y)) i xs ys ->
  eventually (fun fuel => All2i (fun i x y => P i x y fuel) i xs ys).
Proof.
  induction 1 as [i|i x y xs ys head tail ih].
  - exists 0. intros. constructor.
  - destruct (eventually_pair _ _ head ih) as [bound success].
    exists bound. intros fuel enough. destruct (success fuel enough) as [first rest].
    now constructor.
Qed.

Section Recovery.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ)
  (recursive_compatibility : annotation_recursive_compatibility (Σ := Σ)).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation guards := settings.(validation_guard).
Local Abbreviation search := (infer_template (sq wfΣ) (sq hInj) (sq hNorm)
  (sq hComparison) normalize guards).

Definition case_branch_skeleton_ready Γ (ci : case_info) md id p i cd (br : branch term) fuel : Type :=
  declared_constructor Σ (ci.(ci_ind), i) md id cd *
  (eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) *
  (wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (map decl_name br.(bcontext)) cd) *
  (forall Γ', ∥ conv_ctx Σ Γ' (Γ ,,, case_branch_context ci.(ci_ind) md p
      (map decl_name br.(bcontext)) cd) ∥ -> forall hw result,
    search fuel Γ' hw (trans br.(bbody)) = Some result ->
    same_computational_annotations br.(bbody) result.π1))).

Theorem uniform_case_skeleton Γ ci p c brs (source : recovery_case_source (Σ := Σ) Γ ci p c brs)
    (parameters : All (uniform_recovery_skeleton settings Γ) p.(pparams))
    (returns : uniform_recovery_skeleton settings
      (Γ ,,, case_predicate_context ci.(ci_ind) source.(case_source_block) source.(case_source_body) p)
      p.(preturn))
    (scrutinees : uniform_recovery_skeleton settings Γ c)
    (branches : All2i (fun i cd br => eventually
      (case_branch_skeleton_ready Γ ci source.(case_source_block) source.(case_source_body) p i cd br))
      0 source.(case_source_body).(ind_ctors) brs) :
  uniform_recovery_skeleton settings Γ (tCase ci p c brs).
Proof.
  destruct source as [md id ps indices declared hc hret side typed_branches].
  cbn in returns, branches.
  destruct side as [npars predicate instance hwPred cached elimination relevance
    typedArgs finite eta indices_eq sort_eq].
  pose proof (source_parameters := erased_case_parameters wfΣ declared predicate typedArgs).
  assert (children : ctx_inst (fun Γ t A => typing Σ Γ t A *
      typed_erasure_reconstruction Σ Γ t A) Γ p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params)))).
  { eapply ctx_inst_impl; [exact source_parameters|]. intros t A typed. split; [exact typed|].
    intros config compatible. exact (typed_erasure_inference_complete config compatible typed). }
  destruct (erased_arguments_complete children settings recursive_compatibility) as [argument_bound arguments_ready].
  destruct (eventually_all _ p.(pparams) parameters) as [parameter_bound parameter_shapes].
  destruct returns as [return_bound return_shapes].
  destruct scrutinees as [scrutinee_bound scrutinee_shapes].
  destruct (eventually_all2i _ _ _ _ branches) as [branch_bound branch_shapes].
  exists (S (Nat.max argument_bound (Nat.max parameter_bound
    (Nat.max return_bound (Nat.max scrutinee_bound branch_bound))))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  assert (comparisons : forall params,
    All2 (inferred_argument_subject (search fuel) Γ' hw) (map trans p.(pparams)) params ->
    ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ' p.(pparams) params
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥).
  { intros params actual.
    assert (typed_parameters : ∥ ctx_inst (typing Σ) Γ' p.(pparams)
      (List.rev (subst_instance p.(puinst) md.(ind_params))) ∥).
    { exact (sq3 (fun c g a => ctx_inst_cumul_ctx (wfΣ := wfΣ) a
        (conv_ctx_cumul_ctx c) g) contexts hw (sq source_parameters)). }
    destruct typed_parameters as [typed_parameters].
    exact (actual_argument_comparisons settings (search fuel) Γ' hw p.(pparams) params _
      typed_parameters (arguments_ready fuel ltac:(lia) Γ' contexts) actual). }
  cbn [trans infer_template] in found.
  eapply (infer_case_skeleton settings (search fuel) Γ' hw ci p c brs md id result declared);
    [| | | |exact found].
  - intros inferred accepted. exact (scrutinee_shapes fuel ltac:(lia) Γ' contexts hw inferred accepted).
  - intros params actual. exact (actual_argument_skeletons settings fuel Γ Γ' contexts hw
      p.(pparams) params (parameter_shapes fuel ltac:(lia)) actual).
  - intros params actual cache names hwReturn inferred accepted.
    pose (p' := {| puinst := p.(puinst); pparams := params; pcontext := p.(pcontext);
      preturn := p.(preturn); psort := p.(psort); pindices := p.(pindices) |}).
    assert (new_context : case_predicate_context_gen ci.(ci_ind) md id params p.(puinst)
      (map decl_name cache) = inst_case_context params p.(puinst) p.(pcontext)).
    { rw names. change (case_predicate_context ci.(ci_ind) md id p' = inst_case_predicate_context p').
      exact (case_predicate_context_eq (p := p') cached). }
    assert (return_contexts : ∥ conv_ctx Σ
      (Γ' ,,, case_predicate_context_gen ci.(ci_ind) md id params p.(puinst) (map decl_name cache))
      (Γ ,,, case_predicate_context ci.(ci_ind) md id p) ∥).
    { pose proof (compared := comparisons params actual).
      destruct contexts as [contexts]. destruct hw as [hw]. pose proof (new_wf := hwReturn). destruct new_wf as [new_wf].
      destruct compared as [compared].
      destruct (context_conversion_extension wfΣ contexts hw hwPred) as [old_wf old_contexts].
      rw new_context in new_wf |- *.
      rw (case_predicate_context_eq cached) in old_wf, old_contexts |- *.
      pose proof (parameter_contexts := predicate_context_conversion_from_parameters wfΣ hw
        declared instance cached compared old_wf new_wf).
      apply sq. eapply (conv_ctx_trans (wfΣ := wfΣ));
        [exact new_wf|exact old_wf| |exact old_contexts].
      exact (conv_ctx_sym (wfΣ := wfΣ) old_wf new_wf parameter_contexts). }
    exact (return_shapes fuel ltac:(lia) _ return_contexts hwReturn inferred accepted).
  - intros params actual p' instances params_eq.
    pose proof (ready := branch_shapes fuel ltac:(lia)).
    clear found result typed_branches branches branch_shapes.
    induction ready as [i|i cd br cds brs [decl [cache [branch_wf body_shape]]] rest ih];
      [constructor|].
    constructor; [|exact ih]. intros new_cache names hwBody inferred accepted.
    assert (new_context : case_branch_context ci.(ci_ind) md p' (map decl_name new_cache) cd =
      inst_case_context params p.(puinst) br.(bcontext)).
    { rw names (case_branch_context_eq (p := p') (br := br) cache).
      unfold inst_case_branch_context. now rw instances params_eq. }
    assert (body_contexts : ∥ conv_ctx Σ
      (Γ' ,,, case_branch_context ci.(ci_ind) md p' (map decl_name new_cache) cd)
      (Γ ,,, case_branch_context ci.(ci_ind) md p (map decl_name br.(bcontext)) cd) ∥).
    { pose proof (compared := comparisons params actual).
      destruct contexts as [contexts]. destruct hw as [hw]. pose proof (new_wf := hwBody). destruct new_wf as [new_wf].
      destruct compared as [compared].
      destruct (context_conversion_extension wfΣ contexts hw branch_wf) as [old_wf old_contexts].
      rw new_context in new_wf |- *.
      rw (case_branch_context_eq (p := p) (br := br) cache) in old_wf, old_contexts |- *.
      pose proof (parameter_contexts := branch_context_conversion_from_parameters wfΣ hw
        decl instance cache compared old_wf new_wf).
      apply sq. eapply (conv_ctx_trans (wfΣ := wfΣ));
        [exact new_wf|exact old_wf| |exact old_contexts].
      exact (conv_ctx_sym (wfΣ := wfΣ) old_wf new_wf parameter_contexts). }
    exact (body_shape _ body_contexts hwBody inferred accepted).
Qed.
End Recovery.
