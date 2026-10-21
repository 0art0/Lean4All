(* Distributed under the terms of the MIT license. *)
(** Computational structure retained by recovery of erased PCUIC terms. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICSize
  PCUICLiftSubst PCUICClosed PCUICTyping PCUICAnnotatedSpine PCUICCtxInst
  PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness TemplateGlobalHeadCompleteness TemplateGlobalApplicationCompleteness
  TemplateFixpointCompleteness TemplateRecoveryBinders TemplateRecoveryOccurrence PCUICPositivityAnnotations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition ordinary_template_head (raw : Ast.term) :=
  match raw with Ast.tInd _ _ | Ast.tConstruct _ _ _ => false | _ => true end.

Lemma typed_function_ordinary_head {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) {Γ t T} (typed : typing Σ Γ t T) :
  forall na sA sB A B, typing Σ Γ t (tProd na sA sB A B) ->
    ordinary_template_head (application_head (trans t)).
Proof.
  depind typed; cbn [trans application_head ordinary_template_head];
    try (intros; reflexivity).
  - intros. rw application_head_mkApps. eapply IHtyped2; eauto.
  - intros. rw application_head_mkApps. cbn.
    exfalso. eapply sort_assigned_not_product; [exact wfΣ|exact hInj| |eassumption].
    eapply type_Ind; eassumption.
  - intros. rw application_head_mkApps. cbn.
    exfalso. eapply inductive_assigned_not_product; [exact wfΣ|exact hInj| |eassumption].
    eapply type_Construct; eassumption.
  - intros. eapply IHtyped1; eauto.
Qed.

Section Subjects.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation search := (infer_template (sq wfΣ) (sq hInj) (sq hNorm)
  (sq hComparison) normalize settings.(validation_guard)).

Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Lemma ordinary_saturation_none Γ hw raw args (ordinary : ordinary_template_head raw) :
  infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    normalize infer Γ hw raw args = None.
Proof. destruct raw; try reflexivity; discriminate ordinary. Qed.

(** Extending an application walk retains its prefix and the inferred final
    argument. This statement observes subjects, independently of conversion. *)
Lemma apply_arguments_last_subject Γ hw raw initial args last prefix result
    (prefix_found : apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw raw initial args = Some prefix)
    (found : apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw raw initial (args ++ [last]) = Some result) :
  {argument : inferred_term (Σ := Σ) Γ last &
    (infer Γ hw last = Some argument) *
    {na : aname & {sA : sort & {sB : sort & {A : term & {B : term &
      result.π1 = tApp na sA sB A B prefix.π1 argument.π1}}}}}}.
Proof.
  induction args as [|first args ih] in raw, initial, prefix, result, prefix_found, found |- *.
  - cbn [apply_arguments] in prefix_found. injection prefix_found as same. subst prefix.
    cbn [List.app apply_arguments] in found.
    destruct (expose_product (sq wfΣ) (sq hInj) normalize initial)
      as [[f [na [sA [sB [A [B hp]]]]]]|] eqn:exposed; [|discriminate found].
    pose proof (same := expose_product_retains_subject wfΣ hInj normalize initial
      (existT _ f (existT _ na (existT _ sA (existT _ sB (existT _ A
        (existT _ B hp)))))) exposed).
    destruct (infer Γ hw last) as [argument|] eqn:argument_found; [|discriminate found].
    match type of found with
    | context [check_inferred ?a ?b ?c ?d ?e ?cert argument] =>
      destruct (check_inferred a b c d e cert argument) as [[arg checked]|] eqn:checked_found;
        [pose proof (retained := check_inferred_retains_subject wfΣ hInj hNorm hComparison
          normalize cert argument (existT _ arg checked) checked_found)|]
    end; [|discriminate found].
    injection found as equal. subst result. cbn in same, retained |- *.
    exists argument. split; [reflexivity|]. exists na, sA, sB, A, B.
    now rw same retained.
  - cbn [List.app apply_arguments] in prefix_found, found.
    destruct (expose_product (sq wfΣ) (sq hInj) normalize initial)
      as [[f [na [sA [sB [A [B hp]]]]]]|]; [|discriminate found].
    destruct (infer Γ hw first) as [argument|]; [|discriminate found].
    match type of found with
    | context [check_inferred ?a ?b ?c ?d ?e ?cert argument] =>
      destruct (check_inferred a b c d e cert argument) as [[arg checked]|];
        [|discriminate found]
    end.
    match type of prefix_found with
    | context [apply_arguments _ _ _ _ _ _ _ _ ?raw' ?initial' args] =>
      destruct (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
        normalize infer Γ hw raw' initial' args) as [inner|] eqn:inner_found;
        [|discriminate prefix_found];
      destruct (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
        normalize infer Γ hw raw' initial' (args ++ [last])) as [inner_result|]
        eqn:inner_result_found; [|discriminate found];
      destruct (ih raw' initial' inner inner_result inner_found inner_result_found)
        as [last_arg [last_found [na' [sA' [sB' [A' [B' shape]]]]]]]
    end.
    destruct inner as [t [T ht]]. destruct inner_result as [t' [T' ht']].
    injection prefix_found as equal. subst prefix.
    injection found as equal. subst result.
    exists last_arg. split; [exact last_found|].
    exists na', sA', sB', A', B'. exact shape.
Qed.
Lemma infer_ordinary_application_subjects Γ hw raw first args result
    (ordinary : ordinary_template_head raw)
    (found : infer_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw raw (first :: args) = Some result) :
  {initial : inferred_term (Σ := Σ) Γ raw &
    (infer Γ hw raw = Some initial) *
    {walked : inferred_term (Σ := Σ) Γ (Ast.mkApps raw (first :: args)) &
      (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
        normalize infer Γ hw raw initial (first :: args) = Some walked) *
      (result.π1 = walked.π1)}}.
Proof.
  unfold infer_application in found.
  destruct (when_verified_result _ _ _ found) as [canonical accepted].
  rw (ordinary_saturation_none Γ hw raw (first :: args) ordinary) in accepted.
  destruct (infer Γ hw raw) as [initial|] eqn:head_found; [|discriminate accepted].
  destruct (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    normalize infer Γ hw raw initial (first :: args)) as [[t [T ht]]|] eqn:walked;
    [|discriminate accepted].
  injection accepted as equal. subst result.
  exists initial. split; [reflexivity|]. exists (existT _ t (existT _ T ht)).
  split; [exact walked|reflexivity].
Qed.
Lemma infer_projection_subject Γ hw p raw result
    (found : infer_projection (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      normalize infer Γ hw p raw = Some result) :
  {scrutinee : inferred_term (Σ := Σ) Γ raw &
    (infer Γ hw raw = Some scrutinee) *
    {u : Instance.t & {args : list term & {sort : sort &
      result.π1 = tProj p u args sort scrutinee.π1}}}}.
Proof.
  unfold infer_projection in found.
  destruct (from_some_result _ _ _ found) as [[[[md id] cd] pd] [lookup accepted]].
  destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)); [|discriminate accepted].
  destruct (infer Γ hw raw) as [[c [I hc]]|] eqn:scrutinee_found; [|discriminate accepted].
  destruct (expose_type_head normalize Γ I
    (is_type_of_typing (sq wfΣ) (map_squash fst hc))) as [[head exposed]|];
    [|discriminate accepted].
  destruct head; try discriminate accepted.
  repeat match type of accepted with
  | context [match ?decision with left _ => _ | right _ => _ end] =>
    destruct decision; [|discriminate accepted]
  | context [match ?computation with Some _ => _ | None => _ end] =>
    destruct computation; [|discriminate accepted]
  end.
  injection accepted as equal. subst result.
  exists (existT _ c (existT _ I hc)). split; [reflexivity|].
  do 3 eexists. reflexivity.
Qed.
End Subjects.

Lemma skeleton_inductive_data {cf : checker_flags} {Σ Γ ind u args T}
    (typed : typing Σ Γ (tInd ind u args) T) :
  {declared_block & {declared_body &
    declared_inductive Σ ind declared_block declared_body *
    (consistent_instance_ext Σ declared_block.(ind_universes) u *
     ctx_inst (typing Σ) Γ args (List.rev (ind_telescope declared_block declared_body u)))}}.
Proof. depind typed; eauto 8. Qed.

Lemma skeleton_constructor_data {cf : checker_flags} {Σ : global_env_ext}
    {Γ ind k u args T} (typed : typing Σ Γ (tConstruct ind k u args) T) :
  {md & {id & {cd & declared_constructor Σ (ind, k) md id cd *
    (consistent_instance_ext Σ md.(ind_universes) u *
     ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)))}}}.
Proof. depind typed; eauto 8. Qed.

Section Recovery.
Context {cf : checker_flags} {Σ : global_env_ext} (settings : validation_settings Σ)
  (recursive_compatibility : annotation_recursive_compatibility (Σ := Σ)).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation hInj := settings.(validation_injectivity).
Local Abbreviation hNorm := settings.(validation_normalization).
Local Abbreviation hComparison := settings.(validation_comparison_injectivity).
Local Abbreviation normalize := settings.(validation_normalizer).
Local Abbreviation search := (infer_template (sq wfΣ) (sq hInj) (sq hNorm)
  (sq hComparison) normalize settings.(validation_guard)).

Definition uniform_recovery_skeleton Γ t : Type :=
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw result,
    search fuel Γ' hw (trans t) = Some result ->
    same_computational_annotations t result.π1).

Lemma skeleton_product_domain {Γ na sA sB A B T}
    (typed : typing Σ Γ (tProd na sA sB A B) T) : typing Σ Γ A (tSort sA).
Proof.
  destruct (annotated_prod_decl typed) as [_ [u [sorted [equal rel]]]].
  cbn in equal. now subst u.
Qed.

Lemma skeleton_product_body {Γ na sA sB A B T}
    (typed : typing Σ Γ (tProd na sA sB A B) T) :
  typing Σ (Γ ,, vass na sA A) B (tSort sB).
Proof. depind typed; eauto. Qed.

Lemma skeleton_assumption_sorting {Γ na s A}
    (hw : wf_local Σ (Γ ,, vass na s A)) : typing Σ Γ A (tSort s).
Proof.
  destruct (All_local_env_tip hw).2 as [_ [u [typed [equal rel]]]].
  cbn in equal. now subst u.
Qed.

Lemma uniform_product_skeleton Γ na sA sB A B T
    (typed : typing Σ Γ (tProd na sA sB A B) T)
    (domains : uniform_recovery_skeleton Γ A)
    (bodies : uniform_recovery_skeleton (Γ ,, vass na sA A) B) :
  uniform_recovery_skeleton Γ (tProd na sA sB A B).
Proof.
  destruct domains as [domain_bound domain_transport].
  destruct bodies as [body_bound body_transport].
  destruct (typed_erasure_inference_complete settings recursive_compatibility
    (skeleton_product_domain typed)) as [agreement_bound agreements].
  exists (S (Nat.max agreement_bound (Nat.max domain_bound body_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (recovered_product_shape settings fuel Γ' hw na (trans A) (trans B) result found)
    as [domain [domain_found [A' [sA' [hwB [body [body_found [sameA [sB' shape]]]]]]]]].
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  assert (sorted : ∥ typing Σ Γ' A' (tSort sA') ∥).
  { destruct hwB as [hwB]. exact (sq (skeleton_assumption_sorting hwB)). }
  assert (body_contexts : ∥ conv_ctx Σ (Γ' ,, vass na sA' A') (Γ ,, vass na sA A) ∥).
  { destruct contexts as [contexts]. destruct agreement as [agreement]. destruct sorted as [sorted].
    rw -sameA in agreement. apply sq.
    exact (recovered_assumption_context wfΣ hInj hNorm contexts agreement sorted). }
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - rw sameA. exact (domain_transport fuel ltac:(lia) Γ' contexts hw domain domain_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwB body body_found).
Qed.

Lemma recovered_lambda_shape fuel Γ hw na rawA rawbody result
    (found : search (S fuel) Γ hw (Ast.tLambda na rawA rawbody) = Some result) :
  {domain : inferred_term (Σ := Σ) Γ rawA &
    (search fuel Γ hw rawA = Some domain) *
    {sA : sort & {hwbody : ∥ wf_local Σ (Γ ,, vass na sA domain.π1) ∥ &
    {body : inferred_term (Σ := Σ) (Γ ,, vass na sA domain.π1) rawbody &
      (search fuel (Γ ,, vass na sA domain.π1) hwbody rawbody = Some body) *
      {sB : sort & {B : term &
        result.π1 = tLambda na sA sB domain.π1 B body.π1}}}}}}.
Proof.
  cbn [infer_template] in found.
  destruct (search fuel Γ hw rawA) as [domain|] eqn:domain_found; [|discriminate found].
  destruct (expose_sort (sq wfΣ) normalize domain)
    as [[A [sA hpA]]|] eqn:domain_sorted; [|discriminate found].
  pose proof (same := expose_sort_retains_subject wfΣ normalize domain
    (existT _ A (existT _ sA hpA)) domain_sorted).
  cbn in same. subst A.
  destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)); [|discriminate found].
  match type of found with
  | context [search fuel ?extended ?extended_wf rawbody] =>
    destruct (search fuel extended extended_wf rawbody) as [[b [B hpb]]|] eqn:body_found;
      [exists domain; split; [reflexivity|]; exists sA, extended_wf,
        (existT _ b (existT _ B hpb))|]
  end; [|discriminate found].
  destruct computed_assigned_sort as [[sB hB]|]; [|discriminate found].
  destruct normalize_cache_products as [B' cache].
  injection found as equal. subst result. split; [exact body_found|].
  exists sB, B'. reflexivity.
Qed.

Lemma skeleton_lambda_body {Γ na sA sB A B b T}
    (typed : typing Σ Γ (tLambda na sA sB A B b) T) :
  typing Σ (Γ ,, vass na sA A) b B.
Proof. depind typed; eauto. Qed.

Lemma uniform_lambda_skeleton Γ na sA sB A B b T
    (typed : typing Σ Γ (tLambda na sA sB A B b) T)
    (domains : uniform_recovery_skeleton Γ A)
    (bodies : uniform_recovery_skeleton (Γ ,, vass na sA A) b) :
  uniform_recovery_skeleton Γ (tLambda na sA sB A B b).
Proof.
  assert (body_typed : typing Σ (Γ ,, vass na sA A) b B).
  { clear domains bodies. depind typed; eauto. }
  pose proof (domain_typed := skeleton_assumption_sorting (typing_wf_local body_typed)).
  destruct domains as [domain_bound domain_transport].
  destruct bodies as [body_bound body_transport].
  destruct (typed_erasure_inference_complete settings recursive_compatibility domain_typed)
    as [agreement_bound agreements].
  exists (S (Nat.max agreement_bound (Nat.max domain_bound body_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (recovered_lambda_shape fuel Γ' hw na (trans A) (trans b) result found)
    as [domain [domain_found [sA' [hwbody [body [body_found [sB' [B' shape]]]]]]]].
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  assert (body_contexts : ∥ conv_ctx Σ
    (Γ' ,, vass na sA' domain.π1) (Γ ,, vass na sA A) ∥).
  { destruct contexts as [contexts]. destruct agreement as [agreement]. destruct hwbody as [hwbody].
    apply sq. exact (recovered_assumption_context wfΣ hInj hNorm contexts agreement
      (skeleton_assumption_sorting hwbody)). }
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - exact (domain_transport fuel ltac:(lia) Γ' contexts hw domain domain_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwbody body body_found).
Qed.
(** A flattened application extends the same ordinary head walk as its
    prefix. The prefix uses the same callback budget when it is an application. *)
Lemma recovered_application_shape fuel Γ hw rawf rawa prefix result
    (canonical : application_shape rawf)
    (ordinary : ordinary_template_head (application_head rawf))
    (prefix_found : search (if Ast.isApp rawf then S fuel else fuel)
      Γ hw rawf = Some prefix)
    (found : search (S fuel) Γ hw (Ast.mkApps rawf [rawa]) = Some result) :
  {argument : inferred_term (Σ := Σ) Γ rawa &
    (search fuel Γ hw rawa = Some argument) *
    {na : aname & {sA : sort & {sB : sort & {A : term & {B : term &
      result.π1 = tApp na sA sB A B prefix.π1 argument.π1}}}}}}.
Proof.
  destruct (Ast.isApp rawf) eqn:app.
  - destruct rawf; cbn in app; try discriminate app.
    destruct canonical as [nonapp nonempty].
    cbn [application_head] in ordinary.
    rw (application_head_nonapp _ nonapp) in ordinary.
    cbn [Ast.mkApps] in found.
    cbn [infer_template] in prefix_found, found.
    match type of nonempty with context [List.length ?rawargs] =>
      destruct rawargs as [|first args]; [cbn in nonempty; lia|]
    end.
    destruct (infer_ordinary_application_subjects settings (search fuel)
      Γ hw rawf first args prefix ordinary prefix_found)
      as [initial [head_found [walked [walked_found prefix_same]]]].
    destruct (infer_ordinary_application_subjects settings (search fuel)
      Γ hw rawf first (args ++ [rawa]) result ordinary found)
      as [initial' [head_found' [walked' [walked_found' result_same]]]].
    rw head_found in head_found'. injection head_found' as equal. subst initial'.
    destruct (apply_arguments_last_subject settings (search fuel)
      Γ hw rawf initial (first :: args) rawa walked walked' walked_found walked_found')
      as [argument [argument_found [na [sA [sB [A [B shape]]]]]]].
    exists argument. split; [exact argument_found|]. exists na, sA, sB, A, B.
    now rw result_same prefix_same.
  - assert (shape : Ast.mkApps rawf [rawa] = Ast.tApp rawf [rawa]).
    { destruct rawf; cbn in app; try discriminate app; reflexivity. }
    rw (application_head_nonapp _ app) in ordinary.
    revert result found. rw shape. intros result found. cbn [infer_template] in found.
    destruct (infer_ordinary_application_subjects settings (search fuel)
      Γ hw rawf rawa [] result ordinary found)
      as [initial [head_found [walked [walked_found result_same]]]].
    rw prefix_found in head_found. injection head_found as equal. subst initial.
    destruct (apply_arguments_last_subject settings (search fuel)
      Γ hw rawf prefix [] rawa prefix walked eq_refl walked_found)
      as [argument [argument_found [na [sA [sB [A [B shape']]]]]]].
    exists argument. split; [exact argument_found|]. exists na, sA, sB, A, B.
    now rw result_same.
Qed.

Lemma uniform_application_skeleton Γ na sA sB A B f a T
    (typed : typing Σ Γ (tApp na sA sB A B f a) T)
    (heads : uniform_recovery_skeleton Γ f)
    (arguments : uniform_recovery_skeleton Γ a) :
  uniform_recovery_skeleton Γ (tApp na sA sB A B f a).
Proof.
  pose proof (head_typed := annotated_app_head typed).
  pose proof (ordinary := typed_function_ordinary_head wfΣ hInj head_typed
    na sA sB A B head_typed).
  destruct (typed_erasure_inference_complete settings recursive_compatibility head_typed)
    as [inference_bound inferences].
  destruct heads as [head_bound heads]. destruct arguments as [arg_bound arguments].
  exists (S (Nat.max inference_bound (Nat.max head_bound arg_bound))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (inferences (if Ast.isApp (trans f) then S fuel else fuel)
    ltac:(destruct (Ast.isApp (trans f)); lia) Γ' contexts hw)
    as [prefix [prefix_found compared]].
  destruct (recovered_application_shape fuel Γ' hw (trans f) (trans a) prefix result
    (erased_application_shape f) ordinary prefix_found found)
    as [argument [argument_found [na' [sA' [sB' [A' [B' shape]]]]]]].
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - exact (heads (if Ast.isApp (trans f) then S fuel else fuel)
      ltac:(destruct (Ast.isApp (trans f)); lia) Γ' contexts hw prefix prefix_found).
  - exact (arguments fuel ltac:(lia) Γ' contexts hw argument argument_found).
Qed.
Lemma skeleton_definition_sorting {Γ na s b A}
    (hw : wf_local Σ (Γ ,, vdef na s b A)) : typing Σ Γ A (tSort s).
Proof.
  destruct (All_local_env_tip hw).2 as [_ [u [typed [equal rel]]]].
  cbn in equal. now subst u.
Qed.

Lemma skeleton_let_provenance fuel Γ hw na rawvalue rawA rawbody result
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

Lemma uniform_let_skeleton Γ na s b A body cache T
    (typed : typing Σ Γ (tLetIn na s b A body cache) T)
    (domains : uniform_recovery_skeleton Γ A)
    (values : uniform_recovery_skeleton Γ b)
    (bodies : uniform_recovery_skeleton (Γ ,, vdef na s b A) body) :
  uniform_recovery_skeleton Γ (tLetIn na s b A body cache).
Proof.
  destruct domains as [annotation_bound annotation_transport].
  destruct values as [value_bound value_transport].
  destruct bodies as [body_bound body_transport].
  destruct (annotated_let_body typed) as [decl body_typed].
  destruct decl as [b_typed [u [A_typed [equal rel]]]]. cbn in equal. subst u.
  destruct (typed_erasure_inference_complete settings recursive_compatibility A_typed)
    as [domain_bound domains].
  destruct (typed_erasure_inference_complete settings recursive_compatibility b_typed)
    as [value_agreement_bound agreements].
  exists (S (Nat.max domain_bound (Nat.max value_agreement_bound (Nat.max annotation_bound (Nat.max value_bound body_bound))))).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  destruct (skeleton_let_provenance fuel Γ' hw na (trans b) (trans A) (trans body) result found)
    as [domain [domain_found [value [value_found [A' [s' [sameA
      [hwbody [recovered [body_found [cache' shape]]]]]]]]]]].
  destruct (domains fuel ltac:(lia) Γ' contexts hw) as [other [other_found domain_agreement]].
  rw domain_found in other_found. injection other_found as same. subst other.
  destruct (agreements fuel ltac:(lia) Γ' contexts hw) as [other [other_found value_agreement]].
  rw value_found in other_found. injection other_found as same. subst other.
  assert (sorted : ∥ typing Σ Γ' A' (tSort s') ∥).
  { destruct hwbody as [hwbody]. exact (sq (skeleton_definition_sorting hwbody)). }
  assert (body_contexts : ∥ conv_ctx Σ
    (Γ' ,, vdef na s' value.π1 A') (Γ ,, vdef na s b A) ∥).
  { destruct contexts as [contexts]. destruct domain_agreement as [domain_agreement].
    destruct value_agreement as [value_agreement]. destruct sorted as [sorted].
    rw -sameA in domain_agreement. apply sq.
    exact (recovered_definition_context settings.(validation_environment)
      settings.(validation_injectivity) settings.(validation_normalization)
      contexts domain_agreement value_agreement sorted). }
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  - exact (value_transport fuel ltac:(lia) Γ' contexts hw value value_found).
  - rw sameA. exact (annotation_transport fuel ltac:(lia) Γ' contexts hw domain domain_found).
  - exact (body_transport fuel ltac:(lia) _ body_contexts hwbody recovered body_found).
Qed.
Lemma arguments_uniform_skeleton Γ args Δ
    (typed : ctx_inst (typing Σ) Γ args Δ)
    (inputs : All (fun a => forall Γ T, typing Σ Γ a T ->
      uniform_recovery_skeleton Γ a) args) :
  All (uniform_recovery_skeleton Γ) args.
Proof.
  induction typed as [|na s A a args Δ typed tail ih|na s b A args Δ tail ih].
  - constructor.
  - depelim inputs. constructor; eauto.
  - now apply ih.
Qed.

Lemma actual_argument_skeletons fuel Γ Γ' (contexts : ∥ conv_ctx Σ Γ' Γ ∥) hw args recovered
    (inputs : All (fun a => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw result,
      search fuel Γ' hw (trans a) = Some result ->
      same_computational_annotations a result.π1) args)
    (subjects : All2 (inferred_argument_subject (search fuel) Γ' hw)
      (map trans args) recovered) :
  map annotation_skeleton args = map annotation_skeleton recovered.
Proof.
  pose proof (actual := All2_map_left_inv subjects).
  clear subjects. induction actual; depelim inputs; cbn; [reflexivity|].
  f_equal; [|now apply IHactual].
  destruct r as [inferred [inferred_found retained]]. rw -retained.
  exact (s Γ' contexts hw inferred inferred_found).
Qed.

Lemma uniform_inductive_skeleton Γ ind u args T
    (typed : typing Σ Γ (tInd ind u args) T)
    (inputs : All (fun a => forall Γ T, typing Σ Γ a T ->
      uniform_recovery_skeleton Γ a) args) :
  uniform_recovery_skeleton Γ (tInd ind u args).
Proof.
  destruct (skeleton_inductive_data typed)
    as [declared_block [declared_body [declared [instance arguments]]]].
  assert (children : ctx_inst (fun Γ t A => typing Σ Γ t A *
      typed_erasure_reconstruction Σ Γ t A) Γ args
      (List.rev (ind_telescope declared_block declared_body u))).
  { eapply ctx_inst_impl; [exact arguments|]. intros t A ht. split; [exact ht|].
    intros config compatible. exact (typed_erasure_inference_complete config compatible ht). }
  destruct (erased_arguments_complete children settings recursive_compatibility) as [bound ready].
  assert (input_ready : All (uniform_recovery_skeleton Γ) args).
  { exact (arguments_uniform_skeleton Γ args _ arguments inputs). }
  destruct (eventually_all _ args input_ready) as [shape_bound shapes].
  exists (S (Nat.max bound shape_bound)). intros fuel enough Γ' contexts hw result found.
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
    as [recovered [[shape recovered_typed] subjects]].
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  exact (actual_argument_skeletons fuel Γ Γ' contexts hw args recovered
    (shapes fuel ltac:(lia)) subjects).
Qed.

Lemma uniform_constructor_skeleton Γ ind k u args T
    (typed : typing Σ Γ (tConstruct ind k u args) T)
    (inputs : All (fun a => forall Γ T, typing Σ Γ a T ->
      uniform_recovery_skeleton Γ a) args) :
  uniform_recovery_skeleton Γ (tConstruct ind k u args).
Proof.
  destruct (skeleton_constructor_data typed)
    as [declared_block [declared_body [cd [declared [instance arguments]]]]].
  assert (children : ctx_inst (fun Γ t A => typing Σ Γ t A *
      typed_erasure_reconstruction Σ Γ t A) Γ args
      (List.rev (cstr_telescope ind declared_block cd u))).
  { eapply ctx_inst_impl; [exact arguments|]. intros t A ht. split; [exact ht|].
    intros config compatible. exact (typed_erasure_inference_complete config compatible ht). }
  destruct (erased_arguments_complete children settings recursive_compatibility) as [bound ready].
  assert (input_ready : All (uniform_recovery_skeleton Γ) args).
  { exact (arguments_uniform_skeleton Γ args _ arguments inputs). }
  destruct (eventually_all _ args input_ready) as [shape_bound shapes].
  exists (S (Nat.max bound shape_bound)). intros fuel enough Γ' contexts hw result found.
  destruct fuel as [|fuel]; [lia|].
  assert (typed_arguments : ∥ ctx_inst (typing Σ) Γ' args
      (List.rev (cstr_telescope ind declared_block cd u)) ∥).
  { exact (sq3 (fun c g a => ctx_inst_cumul_ctx (wfΣ := settings.(validation_environment)) a
      (conv_ctx_cumul_ctx c) g) contexts hw (sq arguments)). }
  destruct (saturated_constructor_complete settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared instance typed_arguments (ready fuel ltac:(lia) Γ' contexts))
    as [saturated [saturated_found compared]].
  assert (public_found : search (S fuel) Γ' hw (trans (tConstruct ind k u args)) = Some saturated).
  { cbn [trans]. destruct (map trans args) as [|raw raws].
    - cbn [Ast.mkApps infer_template]. now rw saturated_found.
    - cbn [Ast.mkApps infer_template]. unfold infer_application.
      cbn [when_verified Ast.isApp]. rw saturated_found.
      destruct saturated as [t [A certificates]]. reflexivity. }
  rw public_found in found. injection found as same. subst result.
  destruct (saturated_constructor_application_shape settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (search fuel) hw declared saturated saturated_found)
    as [recovered [[shape recovered_typed] subjects]].
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal.
  exact (actual_argument_skeletons fuel Γ Γ' contexts hw args recovered
    (shapes fuel ltac:(lia)) subjects).
Qed.

Lemma uniform_projection_skeleton Γ p u args s c
    (scrutinees : uniform_recovery_skeleton Γ c) :
  uniform_recovery_skeleton Γ (tProj p u args s c).
Proof.
  destruct scrutinees as [bound shapes]. exists (S bound).
  intros fuel enough Γ' contexts hw result found. destruct fuel as [|fuel]; [lia|].
  cbn [trans infer_template] in found.
  destruct (infer_projection_subject settings (search fuel) Γ' hw p (trans c) result found)
    as [scrutinee [scrutinee_found [u' [args' [s' shape]]]]].
  rw shape. unfold same_computational_annotations. cbn [annotation_skeleton].
  f_equal. exact (shapes fuel ltac:(lia) Γ' contexts hw scrutinee scrutinee_found).
Qed.

Lemma recovered_reference_skeleton fuel Γ hw n result
    (found : search fuel Γ hw (Ast.tRel n) = Some result) :
  same_computational_annotations (tRel n) result.π1.
Proof.
  destruct fuel; [discriminate found|]. cbn [infer_template] in found.
  destruct (from_some_result _ _ _ found) as [d [lookup accepted]].
  destruct reduced_principal_type as [A typed].
  injection accepted as same. subst result. reflexivity.
Qed.

Lemma recovered_sort_skeleton fuel Γ hw s result
    (found : search fuel Γ hw (Ast.tSort s) = Some result) :
  same_computational_annotations (tSort s) result.π1.
Proof.
  destruct fuel; [discriminate found|]. cbn [infer_template] in found.
  destruct (decide_reflected (wf_sort_reflect Σ (s := s))); [|discriminate found].
  injection found as same. subst result. reflexivity.
Qed.

Lemma recovered_constant_skeleton fuel Γ hw c u result
    (found : search fuel Γ hw (Ast.tConst c u) = Some result) :
  same_computational_annotations (tConst c u) result.π1.
Proof.
  destruct fuel; [discriminate found|]. cbn [infer_template] in found.
  destruct (from_some_result _ _ _ found) as [decl [lookup accepted]].
  destruct (instance_dec (Σ := Σ) decl.(cst_universes) u); [|discriminate accepted].
  injection accepted as same. subst result. reflexivity.
Qed.

Lemma global_fragment_inductive ind u args :
  global_fragment (trans (tInd ind u args)) = forallb global_fragment (map trans args).
Proof. cbn [trans]. destruct (map trans args); reflexivity. Qed.

Lemma global_fragment_constructor ind k u args :
  global_fragment (trans (tConstruct ind k u args)) = forallb global_fragment (map trans args).
Proof. cbn [trans]. destruct (map trans args); reflexivity. Qed.

Theorem typed_global_recovery_skeleton t :
  forall Γ T, typing Σ Γ t T -> global_fragment (trans t) ->
    uniform_recovery_skeleton Γ t.
Proof.
  induction t using term_forall_list_ind; intros Γ T typed supported.
  all: try solve [cbn [trans global_fragment] in supported; discriminate supported].
  - exists 0. intros fuel enough Γ' contexts hw result found.
    exact (recovered_reference_skeleton fuel Γ' hw n result found).
  - exists 0. intros fuel enough Γ' contexts hw result found.
    exact (recovered_sort_skeleton fuel Γ' hw s result found).
  - cbn [trans global_fragment] in supported. move/andP: supported=> [domain body].
    eapply uniform_product_skeleton; [exact typed| |].
    + eapply IHt1; [exact (skeleton_product_domain typed)|exact domain].
    + eapply IHt2; [exact (skeleton_product_body typed)|exact body].
  - cbn [trans global_fragment] in supported. move/andP: supported=> [domain body].
    pose proof (body_typed := skeleton_lambda_body typed).
    eapply uniform_lambda_skeleton; [exact typed| |].
    + eapply IHt1; [exact (skeleton_assumption_sorting (typing_wf_local body_typed))|exact domain].
    + eapply IHt3; [exact body_typed|exact body].
  - cbn [trans global_fragment] in supported.
    move/andP: supported=> [/andP [value annotation] body].
    destruct (annotated_let_body typed) as [decl body_typed].
    destruct decl as [value_typed [u [A_typed [equal rel]]]]. cbn in equal. subst u.
    eapply uniform_let_skeleton; [exact typed| | |].
    + eapply IHt2; [exact A_typed|exact annotation].
    + eapply IHt1; [exact value_typed|exact value].
    + eapply IHt3; [exact body_typed|exact body].
  - destruct (global_application_inputs (trans t3) (trans t4) supported) as [head argument].
    eapply uniform_application_skeleton; [exact typed| |].
    + eapply IHt3; [exact (annotated_app_head typed)|exact head].
    + eapply IHt4; [exact (annotated_app_argument typed)|exact argument].
  - exists 0. intros fuel enough Γ' contexts hw result found.
    eapply recovered_constant_skeleton; exact found.
  - rw global_fragment_inductive forallb_map in supported.
    eapply uniform_inductive_skeleton; [exact typed|].
    clear typed. induction X as [|arg args child children ih];
      cbn in supported; [constructor|].
    move/andP: supported=> [head tail]. constructor.
    + intros. eapply child; eassumption.
    + now apply ih.
  - rw global_fragment_constructor forallb_map in supported.
    eapply uniform_constructor_skeleton; [exact typed|].
    clear typed. induction X as [|arg args child children ih];
      cbn in supported; [constructor|].
    move/andP: supported=> [head tail]. constructor.
    + intros. eapply child; eassumption.
    + now apply ih.
  - destruct p as [tag value]. destruct value; discriminate supported.
Qed.
Theorem global_constructor_recovery_uniform_positive kn md i Γ t T
    (typed : typing Σ Γ t T) (supported : global_fragment (trans t))
    (positive : positive_cstr Σ kn md i Γ t) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Σ) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing Σ Γ' Conv t result.π1 T ∥ *
       positive_cstr Σ kn md i Γ' result.π1)}).
Proof.
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [inference_bound inferences].
  destruct (typed_global_recovery_skeleton t Γ T typed supported) as [shape_bound shapes].
  exists (Nat.max inference_bound shape_bound). intros fuel enough Γ' contexts hw.
  destruct (inferences fuel ltac:(lia) Γ' contexts hw) as [result [found compared]].
  exists result. split; [exact found|]. split; [exact compared|].
  exact (positive_constructor_annotation_transport Σ kn md i Γ t positive Γ' result.π1
    (shapes fuel ltac:(lia) Γ' contexts hw result found)
    (recovered_subject_closed settings Γ' _ result)).
Qed.

Theorem global_argument_recovery_uniform_positive kn md Γ t T
    (typed : typing Σ Γ t T) (supported : global_fragment (trans t))
    (positive : positive_cstr_arg Σ kn md Γ t) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Σ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Σ) Γ' (trans t) &
      (search fuel Γ' hw (trans t) = Some result) *
      (∥ cumulSpec0 typing Σ Γ' Conv t result.π1 T ∥ *
       positive_cstr_arg Σ kn md Γ' result.π1)}).
Proof.
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [inference_bound inferences].
  destruct (typed_global_recovery_skeleton t Γ T typed supported) as [shape_bound shapes].
  exists (Nat.max inference_bound shape_bound). intros fuel enough Γ' contexts hw.
  destruct (inferences fuel ltac:(lia) Γ' contexts hw) as [result [found compared]].
  exists result. split; [exact found|]. split; [exact compared|].
  exact (positive_argument_annotation_transport Σ kn md Γ t positive Γ' result.π1
    (shapes fuel ltac:(lia) Γ' contexts hw result found)
    (recovered_subject_closed settings Γ' _ result)).
Qed.
End Recovery.
