(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Completeness of applications with inductive and constructor heads *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedSpine PCUICAnnotatedBeta PCUICAnnotatedCumulTyping PCUICClosedTyp
  PCUICConversionBoundary PCUICGlobalEnv PCUICCases PCUICEquality PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  TemplateElaborationCompleteness TemplateGlobalHeadCompleteness.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SpineConversion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Typed application caches are determined up to conversion. Matching the
    argument subjects therefore suffices to compare two annotated spines. *)
Lemma typed_application_spines_conversion {Γ f f' apps apps' T T' U}
    (arguments : All2 (fun a a' => a.(aa_arg) = a'.(aa_arg)) apps apps')
    (typed : typing Σ Γ (mkApps f apps) T)
    (typed' : typing Σ Γ (mkApps f' apps') T')
    (heads : cumulSpec0 typing Σ Γ Conv f f' U) :
  cumulSpec0 typing Σ Γ Conv (mkApps f apps) (mkApps f' apps') T.
Proof.
  induction arguments as [|[na sA sB A B a] [na' sA' sB' A' B' a'] apps apps' same rest ih]
    in f, f', T, T', U, typed, typed', heads |- *.
  - cbn in *. exact (reconstructed_subject_retype wfΣ heads typed).
  - cbn in same. subst a'. cbn in typed, typed' |- *.
    destruct (annotated_mkApps_head typed) as [V current].
    destruct (annotated_mkApps_head typed') as [V' current'].
    pose proof (left_head := annotated_app_head current).
    pose proof (right_head := annotated_app_head current').
    pose proof (head_agreement := reconstructed_subject_retype wfΣ heads left_head).
    pose proof (arg_agreement := cumul_Refl typing Σ Γ Conv a A (annotated_app_argument current)).
    exact (ih _ _ _ _ _ typed typed'
      (reconstructed_application_conversion wfΣ hInj head_agreement arg_agreement right_head)).
Qed.
End SpineConversion.

Lemma app_spine_tel_arguments tel s T σ args :
  #|args| = context_assumptions tel ->
  map aa_arg (app_spine_tel tel s T σ args) = args.
Proof.
  induction tel as [|[na [b|] A sd] tel ih] in σ, args |- *; cbn.
  - intros bound. destruct args; [reflexivity|discriminate bound].
  - exact (ih _ _).
  - destruct args as [|arg args]; [discriminate|]. intros bound. cbn. f_equal.
    apply ih. cbn [context_assumptions List.length] in bound. lia.
Qed.

Section SearchSubjects.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat).

(** The subject a check returns is the one it was given.  This is a
    computation on the answer, so it stays data whatever the certificates
    say. *)
Lemma check_inferred_retains_subject {Γ raw A s} (sorted : ∥ typing Σ Γ A (tSort s) ∥)
    (inferred : inferred_term (Σ := Σ) Γ raw) (checked : checked_term (Σ := Σ) Γ raw A)
    (success : check_inferred (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel sorted inferred = Some checked) :
    checked.π1 = inferred.π1.
Proof.
  destruct inferred as [t [I hpf]]. unfold check_inferred in success.
  destruct (Classes.eq_dec I A).
  - injection success as same. subst checked. reflexivity.
  - destruct (computed_assigned_sort (sq wfΣ) (sq hInj) normalize head_fuel
      (map_squash fst hpf)) as [[sI hI]|]; [|discriminate success].
    destruct (when_verified_result _ _ _ success) as [equal found].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [hs|invalid];
      [|discriminate found].
    destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      conversion_budget normalize (align_type_sort (sq wfΣ) hI hs equal) sorted
      (sort_of_sort (sq wfΣ) sorted)); [|discriminate found].
    injection found as same. subst checked. reflexivity.
Qed.

Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).

Definition inferred_argument_subject Γ (hwΓ : ∥ wf_local Σ Γ ∥) raw arg : Type :=
  {inferred & (infer Γ hwΓ raw = Some inferred) * (inferred.π1 = arg)}.

Lemma walk_arguments_subjects fuel Γ (hwΓ : ∥ wf_local Σ Γ ∥) tel hwTel rawargs
    (result : argument_result (Σ := Σ) Γ rawargs tel)
    (success : walk_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer fuel Γ hwΓ tel hwTel rawargs = Some result) :
  All2 (inferred_argument_subject Γ hwΓ) rawargs result.π1.
Proof.
  induction fuel as [|fuel ih] in tel, hwTel, rawargs, result, success |- *;
    destruct tel as [|[na [b|] A sd] tel].
  all: try (destruct rawargs; [injection success as same; subst result; constructor|discriminate success]).
  all: cbn [walk_arguments] in success; try discriminate success.
  - match type of success with context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hw _] =>
      destruct (walk_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
        infer fuel Γ hwΓ _ hw rawargs) as [[args hargs]|] eqn:rest
    end; [|discriminate success].
    injection success as same. subst result. exact (ih _ _ _ _ rest).
  - destruct rawargs as [|rawarg rawargs]; [discriminate success|].
    destruct (infer Γ hwΓ rawarg) as [inferred|] eqn:found; [|discriminate success].
    match type of success with context [check_inferred _ _ _ _ _ _ _ ?sorted _] =>
      destruct (check_inferred (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel sorted inferred)
        as [[arg harg]|] eqn:checked;
      [pose proof (retained := check_inferred_retains_subject sorted inferred
        (existT _ arg harg) checked)|]
    end; [|discriminate success].
    match type of success with context [walk_arguments _ _ _ _ _ _ _ _ _ _ _ _ ?hw _] =>
      destruct (walk_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
        infer fuel Γ hwΓ _ hw rawargs) as [[args hargs']|] eqn:rest
    end; [|discriminate success].
    injection success as same. subst result. constructor.
    + exists inferred. split; [exact found|now symmetry].
    + exact (ih _ _ _ _ rest).
Qed.

Lemma inferred_argument_subjects_unique {Γ} (hwΓ : ∥ wf_local Σ Γ ∥) {rawargs args args'}
    (left : All2 (inferred_argument_subject Γ hwΓ) rawargs args)
    (right : All2 (inferred_argument_subject Γ hwΓ) rawargs args') : args = args'.
Proof.
  induction left in args', right |- *; depelim right; [reflexivity|].
  destruct r as [inferred [found same]].
  match goal with h : inferred_argument_subject _ _ _ _ |- _ =>
    destruct h as [inferred' [found' same']]
  end.
  rw found in found'. injection found' as equal. subst inferred'.
  f_equal; [congruence|now apply IHleft].
Qed.

Lemma apply_arguments_subjects Γ (hwΓ : ∥ wf_local Σ Γ ∥) rawf
    (initial : inferred_term (Σ := Σ) Γ rawf) rawargs
    (result : inferred_term (Σ := Σ) Γ (Ast.mkApps rawf rawargs))
    (success : apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer Γ hwΓ rawf initial rawargs = Some result) :
  {apps & (result.π1 = mkApps initial.π1 apps) *
    All2 (inferred_argument_subject Γ hwΓ) rawargs (map aa_arg apps)}.
Proof.
  induction rawargs as [|rawarg rawargs ih] in rawf, initial, result, success |- *.
  - cbn [apply_arguments] in success. injection success as same. subst result.
    exists []. split; [reflexivity|constructor].
  - cbn [apply_arguments] in success.
    destruct (expose_product (sq wfΣ) (sq hInj) normalize head_fuel initial)
      as [[f [na [sA [sB [A [B hprod]]]]]]|] eqn:exposed;
      [|discriminate success].
    pose proof (samef := expose_product_retains_subject wfΣ hInj normalize head_fuel initial
      (existT _ f (existT _ na (existT _ sA (existT _ sB (existT _ A
        (existT _ B hprod)))))) exposed).
    destruct (infer Γ hwΓ rawarg) as [inferred|] eqn:found; [|discriminate success].
    match type of success with
    | context [check_inferred ?a ?b ?c ?d ?e ?g ?h ?cert inferred] =>
      destruct (check_inferred a b c d e g h cert inferred)
        as [[arg harg]|] eqn:checked; [|discriminate success];
      pose proof (retained := check_inferred_retains_subject cert inferred
        (existT _ arg harg) checked)
    end.
    match type of success with
    | context [apply_arguments _ _ _ _ _ _ _ _ _ _ ?newraw ?newhead rawargs] =>
      destruct (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
        infer Γ hwΓ newraw newhead rawargs) as [inner|] eqn:walked;
      [destruct (ih newraw newhead inner walked) as [apps [shape subjects]]|]
    end; [|discriminate success].
    destruct inner as [t [T hinner]]. injection success as same. subst result.
    exists (mk_app_annot na sA sB A B arg :: apps). split.
    + cbn in shape, samef |- *. rw shape samef. reflexivity.
    + constructor; [exists inferred; split; [exact found|now symmetry]|exact subjects].
Qed.
End SearchSubjects.

Lemma matching_spine_arguments (apps apps' : list app_annot) : map aa_arg apps = map aa_arg apps' ->
  All2 (fun a a' => a.(aa_arg) = a'.(aa_arg)) apps apps'.
Proof.
  induction apps as [|a apps ih] in apps' |- *; destruct apps' as [|a' apps'];
    cbn; intro same; try discriminate; [constructor|].
  injection same as head tail. constructor; [exact head|now apply ih].
Qed.


Section SaturationAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).

(** A completed telescope walk and ordinary application inference use the
    same inferred subjects. The annotated beta theorem then identifies the
    saturated result with the application of the eta-expanded head. *)
Theorem eta_application_walk_conversion {Γ Δ t T s rawf rawargs args saturated U}
    (hwΓ : ∥ wf_local Σ Γ ∥) (body : ∥ typing Σ (Γ ,,, Δ) t T ∥)
    (sorted : ∥ typing Σ (Γ ,,, Δ) T (tSort s) ∥)
    (walked : ∥ ctx_inst (typing Σ) Γ args (List.rev Δ) ∥)
    (subjects : All2 (inferred_argument_subject infer Γ hwΓ) rawargs args)
    (initial : inferred_term (Σ := Σ) Γ rawf)
    (heads : ∥ cumulSpec0 typing Σ Γ Conv (it_mkLambda_or_LetIn Δ T s t) initial.π1 U ∥)
    (result : inferred_term (Σ := Σ) Γ (Ast.mkApps rawf rawargs))
    (success : apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer Γ hwΓ rawf initial rawargs = Some result)
    (collapsed : forall σ, context_subst Δ args σ -> subst0 σ t = saturated) :
  ∥ cumulSpec0 typing Σ Γ Conv result.π1 saturated result.π2.π1 ∥.
Proof.
  destruct (apply_arguments_subjects wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
    infer Γ hwΓ rawf initial rawargs result success) as [apps [shape applied_subjects]].
  pose proof (sameargs := inferred_argument_subjects_unique infer hwΓ subjects applied_subjects).
  pose proof (ctx := hwΓ). destruct ctx as [hwΓ0].
  pose proof (bdy := body). destruct bdy as [body0].
  pose proof (srt := sorted). destruct srt as [sorted0].
  pose proof (wlk := walked). destruct wlk as [walked0].
  pose proof (hds := heads). destruct hds as [heads0].
  pose proof (res := result.π2.π2). destruct res as [[typed_res read_res]].
  apply sq.
  destruct (annotated_beta_telescope (wfΣ := wfΣ) walked0 body0 sorted0)
    as [σ [substitution beta]].
  assert (context : context_subst Δ args σ).
  { pose proof (same := ctx_inst_sub_spec walked0). rw same in substitution.
    injection substitution as equal. subst σ. exact (ctx_inst_context_subst walked0). }
  rw (collapsed σ context) in beta.
  assert (canonical_args : map aa_arg (app_spine Δ s T args) = args).
  { apply app_spine_tel_arguments.
    exact (ctx_inst_length walked0). }
  assert (typed_result : typing Σ Γ (mkApps initial.π1 apps) result.π2.π1).
  { rw -shape. exact typed_res. }
  pose proof (spines := typed_application_spines_conversion wfΣ hInj
    (matching_spine_arguments _ _ (eq_trans canonical_args sameargs))
    (cumul_typing wfΣ _ Conv _ _ _ beta).1 typed_result heads0).
  assert (compared : cumulSpec0 typing Σ Γ Conv result.π1 saturated (subst0 σ T)).
  { rw shape. eapply cumul_Trans; [exact (wf_local_closed_context hwΓ0)| |exact beta].
    exact (cumul_Sym typing Σ Γ Conv _ _ _ spines). }
  exact (reconstructed_subject_retype wfΣ compared typed_res).
Qed.
End SaturationAgreement.

Section SaturatedSubjects.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).

Lemma saturated_inductive_application_shape {Γ ind u md id rawargs} (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_inductive Σ ind md id)
    (result : inferred_term (Σ := Σ) Γ (Ast.mkApps (Ast.tInd ind u) rawargs))
    (success : infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tInd ind u) rawargs = Some result) :
  {args & (result.π1 = tInd ind u args) *
    ∥ ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u)) ∥ *
    All2 (inferred_argument_subject infer Γ hwΓ) rawargs args}.
Proof.
  pose proof (lookup := declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_inductive_lookup_gen in lookup.
  change (lookup_inductive Σ ind = Some (md, id)) in lookup.
  cbn [infer_saturated_application] in success.
  destruct (from_some_result _ _ result success) as [[md' id'] [found accepted]].
  pose proof (equal := eq_trans (eq_sym lookup) found). injection equal as same.
  inversion same; subst md' id'. cbn [fst snd] in accepted.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
  match type of accepted with
  | context [walk_arguments _ _ _ _ _ _ _ _ ?n ?Γ' ?hw ?tel ?hwt ?raw] =>
    destruct (walk_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel infer n Γ' hw tel hwt raw)
      as [[args hargs]|] eqn:walk;
    [pose proof (subjects := walk_arguments_subjects wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel infer n Γ' hw tel hwt raw
      (existT _ args hargs) walk)|]
  end; [|discriminate accepted].
  injection accepted as same. subst result. exists args. split; [split|];
    [reflexivity|exact (map_squash fst hargs)|exact subjects].
Qed.

Lemma saturated_constructor_application_shape {Γ ind k u md id cd rawargs} (hwΓ : ∥ wf_local Σ Γ ∥)
    (declared : declared_constructor Σ (ind, k) md id cd)
    (result : inferred_term (Σ := Σ) Γ (Ast.mkApps (Ast.tConstruct ind k u) rawargs))
    (success : infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      infer Γ hwΓ (Ast.tConstruct ind k u) rawargs = Some result) :
  {args & (result.π1 = tConstruct ind k u args) *
    ∥ ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind md cd u)) ∥ *
    All2 (inferred_argument_subject infer Γ hwΓ) rawargs args}.
Proof.
  pose proof (lookup := declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_constructor_lookup_gen in lookup.
  change (lookup_constructor Σ ind k = Some (md, id, cd)) in lookup.
  cbn [infer_saturated_application] in success.
  destruct (from_some_result _ _ result success) as [[[md' id'] cd'] [found accepted]].
  pose proof (equal := eq_trans (eq_sym lookup) found). injection equal as same.
  inversion same; subst md' id' cd'. cbn [fst snd] in accepted.
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|discriminate accepted].
  match type of accepted with
  | context [walk_arguments _ _ _ _ _ _ _ _ ?n ?Γ' ?hw ?tel ?hwt ?raw] =>
    destruct (walk_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel infer n Γ' hw tel hwt raw)
      as [[args hargs]|] eqn:walk;
    [pose proof (subjects := walk_arguments_subjects wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel infer n Γ' hw tel hwt raw
      (existT _ args hargs) walk)|]
  end; [|discriminate accepted].
  injection accepted as same. subst result. exists args. split; [split|];
    [reflexivity|exact (map_squash fst hargs)|exact subjects].
Qed.
End SaturatedSubjects.

Fixpoint application_head (raw : Ast.term) : Ast.term :=
  match raw with Ast.tApp head _ => application_head head | _ => raw end.

Lemma application_head_mkApps raw args : application_head (Ast.mkApps raw args) = application_head raw.
Proof. destruct raw, args; reflexivity. Qed.

(** The declaration and the instance are read from the environment, so they
    stay data; the instance of the telescope is recovered from the
    derivation, so it is a proposition. *)
Definition canonical_global_head {cf : checker_flags} (Σ : global_env_ext) Γ raw : Type :=
  match raw with
  | Ast.tInd ind u =>
      {md & {id & declared_inductive Σ ind md id * consistent_instance_ext Σ md.(ind_universes) u *
        ∥ ctx_inst (typing Σ) (Γ ,,, ind_telescope md id u)
          (to_extended_list (ind_telescope md id u))
          (List.rev (ind_telescope md id u)) ∥}}
  | Ast.tConstruct ind k u =>
      {md & {id & {cd & declared_constructor Σ (ind, k) md id cd *
        consistent_instance_ext Σ md.(ind_universes) u *
        ∥ ctx_inst (typing Σ) (Γ ,,, cstr_telescope ind md cd u)
          (to_extended_list (cstr_telescope ind md cd u))
          (List.rev (cstr_telescope ind md cd u)) ∥}}}
  | _ => unit
  end.

Section ApplicationOrigin.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ)) (conversion_budget : nat).

Lemma sort_assigned_not_product {Γ t s na sA sB A B}
    (typed : typing Σ Γ t (tSort s)) (function : typing Σ Γ t (tProd na sA sB A B)) : False.
Proof.
  destruct (inferred_product_head wfΣ hInj typed function
    (PCUICDeepNormal.dn_red_refl Σ Γ (tSort s)) (PCUICDeepNormal.dn_whnf_sort Σ Γ s))
    as [? [? [? [? [? impossible]]]]]. discriminate impossible.
Qed.

Lemma inductive_assigned_not_product {Γ t ind u args na sA sB A B}
    (typed : typing Σ Γ t (tInd ind u args)) (function : typing Σ Γ t (tProd na sA sB A B)) : False.
Proof.
  destruct (inferred_product_head wfΣ hInj typed function
    (PCUICDeepNormal.dn_red_refl Σ Γ (tInd ind u args)) (PCUICDeepNormal.dn_whnf_ind Σ Γ ind u args))
    as [? [? [? [? [? impossible]]]]]. discriminate impossible.
Qed.

Definition function_head_statement (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t _ | ej_check Γ raw t _ | ej_sort Γ raw t _
  | ej_product Γ raw t _ _ _ _ _ | ej_inductive Γ raw t _ _ _ =>
      forall na sA sB A B, ∥ typing Σ Γ t (tProd na sA sB A B) ∥ ->
        ∥ wf_local Σ Γ ∥ -> canonical_global_head Σ Γ (application_head raw)
  | _ => unit
  end.

(** A global head used as a function comes from the eta rule. A saturated
    inductive or constructor cannot acquire a product type by conversion. *)
Theorem annotation_function_head {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  function_head_statement j.
Proof.
  induction derivation; cbn [function_head_statement application_head canonical_global_head] in *;
    try exact tt; try (intros; exact tt).
  - intros na0 sA0 sB0 A0 B0 typed hw. rw application_head_mkApps.
    refine (IHderivation1 na sA sB A B _ hw).
    exact (map_squash (fun p => p.1.1) (annotation_recovery wfΣ hInj hNorm hComparison
      normalize conversion_budget derivation1 hw)).
  - intros na sA sB A B typed hw. exfalso.
    pose proof (ctx := hw). destruct ctx as [hw0].
    pose proof (ht := typed). destruct ht as [typed0].
    pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison normalize
      conversion_budget derivation hw).
    destruct rec as [rec0].
    eapply sort_assigned_not_product; [|exact typed0].
    eapply type_Ind; [exact hw0|exact d|exact c|exact rec0].
  - intros na sA sB A B typed hw. exfalso.
    pose proof (ctx := hw). destruct ctx as [hw0].
    pose proof (ht := typed). destruct ht as [typed0].
    pose proof (rec := annotation_recovery wfΣ hInj hNorm hComparison normalize
      conversion_budget derivation hw).
    destruct rec as [rec0].
    eapply inductive_assigned_not_product; [|exact typed0].
    eapply type_Construct; [exact hw0|exact d|exact c|exact rec0].
  - intros na sA sB A B typed hw. exists md, id. split; [split; assumption|].
    exact (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation2
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw)).
  - intros na sA sB A B typed hw. exists md, id, cd. split; [split; assumption|].
    exact (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation2
      (annotation_recovery wfΣ hInj hNorm hComparison normalize conversion_budget derivation1 hw)).
  - exact IHderivation.
  - exact IHderivation.
  - exact IHderivation.
  - exact IHderivation.
Qed.
End ApplicationOrigin.

Section GlobalApplicationSearch.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget
    head_fuel guards).

Lemma ordinary_saturated_search_agreement fuel {Γ rawhead rawargs}
    (hwΓ : ∥ wf_local Σ Γ ∥) (origin : canonical_global_head Σ Γ rawhead)
    (initial : inferred_term (Σ := Σ) Γ rawhead)
    (head_success : search (S (S fuel)) Γ hwΓ rawhead = Some initial)
    (ordinary saturated : inferred_term (Σ := Σ) Γ (Ast.mkApps rawhead rawargs))
    (ordinary_success : apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      (search (S (S fuel))) Γ hwΓ rawhead initial rawargs = Some ordinary)
    (saturated_success : infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      (search (S (S fuel))) Γ hwΓ rawhead rawargs = Some saturated) :
  ∥ cumulSpec0 typing Σ Γ Conv ordinary.π1 saturated.π1 ordinary.π2.π1 ∥.
Proof.
  destruct rawhead as [n|var|ev eargs|s0|cast kind ty|na0 dom cod|na0 dom body0|na0 val ty body0|f rawspine|c u|ind u|ind k u|ci p c brs|p c|ds n|ds n|i|f|str|u arr def ty]; try discriminate saturated_success.
  - destruct origin as [md [id [[declared instance] typed]]].
    pose proof (boundary := map_squash (fun h =>
      conv_boundary_ind_telescope (wfΣ := wfΣ) h declared instance) hwΓ).
    assert (body : ∥ typing Σ (Γ ,,, ind_telescope md id u)
      (tInd ind u (to_extended_list (ind_telescope md id u)))
      (tSort id.(ind_sort)@[u]) ∥).
    { pose proof (b := boundary). destruct b as [boundary0].
      pose proof (inst := typed). destruct inst as [typed0]. apply sq.
      eapply type_Ind; [exact boundary0.1|exact declared|exact instance|exact typed0]. }
    assert (sorted : ∥ typing Σ (Γ ,,, ind_telescope md id u)
      (tSort id.(ind_sort)@[u]) (tSort (Sort.super id.(ind_sort)@[u])) ∥).
    { pose proof (b := boundary). destruct b as [boundary0]. apply sq.
      apply type_Sort; [exact boundary0.1|exact boundary0.2]. }
    destruct (search_inductive_eta_complete wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      reads guards fuel hwΓ declared instance typed sorted) as [head [found compared]].
    rw head_success in found. injection found as same. subst head.
    destruct (saturated_inductive_application_shape wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      (search (S (S fuel))) hwΓ declared saturated saturated_success) as [args [[shape walked] subjects]].
    rw shape. eapply (eta_application_walk_conversion wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      (search (S (S fuel))) hwΓ body sorted walked subjects initial compared ordinary ordinary_success).
    intros σ context. exact (subst_extended_inductive ind u _ _ _ context).
  - destruct origin as [md [id [cd [[declared instance] typed]]]].
    pose proof (hwΔ := map_squash (fun h =>
      conv_boundary_cstr_telescope (wfΣ := wfΣ) h declared instance) hwΓ).
    assert (body : ∥ typing Σ (Γ ,,, cstr_telescope ind md cd u)
      (tConstruct ind k u (to_extended_list (cstr_telescope ind md cd u)))
      (cstr_node_type ind md cd u (to_extended_list (cstr_telescope ind md cd u))) ∥).
    { pose proof (b := hwΔ). destruct b as [hwΔ0].
      pose proof (inst := typed). destruct inst as [typed0]. apply sq.
      eapply type_Construct; eassumption. }
    pose proof (sorted := sq2 (fun h i =>
      conv_boundary_cstr_type_sorting (wfΣ := wfΣ) h declared instance i) hwΔ typed).
    destruct (search_constructor_eta_complete wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      reads guards fuel hwΓ declared instance typed sorted) as [head [found compared]].
    rw head_success in found. injection found as same. subst head.
    destruct (saturated_constructor_application_shape wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      (search (S (S fuel))) hwΓ declared saturated saturated_success) as [args [[shape walked] subjects]].
    rw shape. eapply (eta_application_walk_conversion wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      (search (S (S fuel))) hwΓ body sorted walked subjects initial compared ordinary ordinary_success).
    intros σ context. exact (subst_extended_constructor ind k u _ _ _ context).
Qed.

Lemma saturated_search_not_function fuel {Γ rawhead rawargs na sA sB A B}
    (hwΓ : ∥ wf_local Σ Γ ∥) (origin : canonical_global_head Σ Γ rawhead)
    (result : inferred_term (Σ := Σ) Γ (Ast.mkApps rawhead rawargs))
    (success : infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      (search fuel) Γ hwΓ rawhead rawargs = Some result)
    (function : ∥ typing Σ Γ result.π1 (tProd na sA sB A B) ∥) : False.
Proof.
  destruct rawhead as [n|var|ev eargs|s0|cast kind ty|na0 dom cod|na0 dom body0|na0 val ty body0|f rawspine|c u|ind u|ind k u|ci p c brs|p c|ds n|ds n|i|f|str|u arr def ty]; try discriminate success.
  - destruct origin as [md [id [[declared instance] typed]]].
    destruct (saturated_inductive_application_shape wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      (search fuel) hwΓ declared result success) as [args [[shape walked] subjects]].
    rw shape in function.
    pose proof (fn := function). destruct fn as [function0].
    pose proof (ctx := hwΓ). destruct ctx as [hwΓ0].
    pose proof (inst := walked). destruct inst as [walked0].
    eapply (sort_assigned_not_product wfΣ hInj); [|exact function0].
    eapply type_Ind; eassumption.
  - destruct origin as [md [id [cd [[declared instance] typed]]]].
    destruct (saturated_constructor_application_shape wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel
      (search fuel) hwΓ declared result success) as [args [[shape walked] subjects]].
    rw shape in function.
    pose proof (fn := function). destruct fn as [function0].
    pose proof (ctx := hwΓ). destruct ctx as [hwΓ0].
    pose proof (inst := walked). destruct inst as [walked0].
    eapply (inductive_assigned_not_product wfΣ hInj); [|exact function0].
    eapply type_Construct; eassumption.
Qed.
End GlobalApplicationSearch.

Section ApplicationCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search :=
  (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget
    head_fuel guards).
Local Abbreviation agreement :=
  (inference_agreement wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).

Lemma canonical_global_head_transport {Γ Γ' raw}
    (hwΓ : ∥ wf_local Σ Γ ∥) (contexts : ∥ conv_ctx Σ Γ' Γ ∥)
    (hwΓ' : ∥ wf_local Σ Γ' ∥)
    (origin : canonical_global_head Σ Γ raw) : canonical_global_head Σ Γ' raw.
Proof.
  destruct raw; try exact tt.
  - destruct origin as [md [id [[declared instance] typed]]].
    exists md, id. split; [split; assumption|].
    exact (sq4 (fun c g g' i =>
      let shift := context_cumulativity_wf_local (wfΣ := wfΣ) (conv_ctx_cumul_ctx c) g'
        (conv_boundary_ind_telescope (wfΣ := wfΣ) g declared instance).1 in
      ctx_inst_cumul_ctx (wfΣ := wfΣ) i shift.2 shift.1)
      contexts hwΓ hwΓ' typed).
  - destruct origin as [md [id [cd [[declared instance] typed]]]].
    exists md, id, cd. split; [split; assumption|].
    exact (sq4 (fun c g g' i =>
      let shift := context_cumulativity_wf_local (wfΣ := wfΣ) (conv_ctx_cumul_ctx c) g'
        (conv_boundary_cstr_telescope (wfΣ := wfΣ) g declared instance) in
      ctx_inst_cumul_ctx (wfΣ := wfΣ) i shift.2 shift.1)
      contexts hwΓ hwΓ' typed).
Qed.

Lemma infer_application_ordinary_complete fuel {Γ rawhead rawargs reference A}
    (hwΓ : ∥ wf_local Σ Γ ∥) (canonical : Ast.isApp rawhead = false)
    (nonempty : 0 < #|rawargs|) (origin : canonical_global_head Σ Γ rawhead)
    (initial : inferred_term (Σ := Σ) Γ rawhead)
    (head_success : search (S (S fuel)) Γ hwΓ rawhead = Some initial)
    (ordinary : inferred_term (Σ := Σ) Γ (Ast.mkApps rawhead rawargs))
    (ordinary_success : apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      (search (S (S fuel))) Γ hwΓ rawhead initial rawargs = Some ordinary)
    (subjects : ∥ cumulSpec0 typing Σ Γ Conv reference ordinary.π1 A ∥) :
  {result & (infer_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
      conversion_budget head_fuel
      (search (S (S fuel))) Γ hwΓ rawhead rawargs = Some result) *
    ∥ cumulSpec0 typing Σ Γ Conv reference result.π1 A ∥}.
Proof.
  destruct rawargs as [|rawarg rawargs]; [cbn in nonempty; lia|].
  unfold infer_application. apply when_verified_complete; [now rw canonical|]. intro checked_shape.
  cbn [fst snd].
  destruct (infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    (search (S (S fuel))) Γ hwΓ rawhead (rawarg :: rawargs)) as [saturated|] eqn:saturation.
  - pose proof (same := ordinary_saturated_search_agreement wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards fuel hwΓ origin initial head_success
      ordinary saturated ordinary_success saturation).
    destruct saturated as [t [T hsat]].
    eexists. split; [reflexivity|].
    pose proof (sm := same). destruct sm as [same0].
    pose proof (sub := subjects). destruct sub as [subjects0].
    pose proof (ctx := hwΓ). destruct ctx as [hwΓ0]. apply sq.
    pose proof (typed_ordinary := (cumul_typing wfΣ _ Conv _ _ _ subjects0).2).
    pose proof (same' := reconstructed_subject_retype wfΣ same0 typed_ordinary).
    eapply cumul_Trans;
      [exact (wf_local_closed_context hwΓ0)|exact subjects0|exact same'].
  - rw head_success ordinary_success. destruct ordinary as [t [T hord]].
    eexists. split; [reflexivity|exact subjects].
Qed.

Lemma search_single_application_complete fuel
    {Γ rawf rawa f a na sA sB A B} (hwΓ : ∥ wf_local Σ Γ ∥)
    (canonical : Ast.isApp rawf = false) (origin : canonical_global_head Σ Γ rawf)
    (head : inferred_term (Σ := Σ) Γ rawf)
    (argument : inferred_term (Σ := Σ) Γ rawa)
    (head_success : search (S (S fuel)) Γ hwΓ rawf = Some head)
    (heads : ∥ cumulSpec0 typing Σ Γ Conv f head.π1 (tProd na sA sB A B) ∥)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a argument.π1 A ∥)
    (argument_success : search (S (S fuel)) Γ hwΓ rawa = Some argument) :
  agreement Γ (Ast.mkApps rawf [rawa])
    (tApp na sA sB A B f a) (subst0 [a] B) (S (S (S fuel))) hwΓ.
Proof.
  assert (shape : Ast.mkApps rawf [rawa] = Ast.tApp rawf [rawa]).
  { destruct rawf; cbn in canonical; try discriminate; reflexivity. }
  destruct (answered (apply_single_argument_complete wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel reads (search (S (S fuel))) hwΓ head argument heads
    arguments argument_success)) as [ordinary [ordinary_success compared]].
  destruct (infer_application_ordinary_complete fuel (rawargs := [rawa]) hwΓ canonical ltac:(cbn; lia) origin
    head head_success ordinary ordinary_success compared) as [result [success subjects]].
  unfold inference_agreement. rw shape.
  remember (S (S fuel)) as remaining eqn:remaining_spec.
  cbn [infer_template]. subst remaining. rw success.
  exists result. split; [reflexivity|exact subjects].
Qed.

Lemma search_append_application_complete fuel
    {Γ rawhead rawargs rawa f a na sA sB A B} (hwΓ : ∥ wf_local Σ Γ ∥)
    (canonical : Ast.isApp rawhead = false) (nonempty : 0 < #|rawargs|)
    (origin : canonical_global_head Σ Γ rawhead)
    (prefix : agreement Γ (Ast.tApp rawhead rawargs) f (tProd na sA sB A B) (S (S (S fuel))) hwΓ)
    (argument : inferred_term (Σ := Σ) Γ rawa)
    (arguments : ∥ cumulSpec0 typing Σ Γ Conv a argument.π1 A ∥)
    (argument_success : search (S (S fuel)) Γ hwΓ rawa = Some argument) :
  agreement Γ (Ast.tApp rawhead (rawargs ++ [rawa]))
    (tApp na sA sB A B f a) (subst0 [a] B) (S (S (S fuel))) hwΓ.
Proof.
  destruct prefix as [prefix [prefix_success heads]].
  destruct rawargs as [|first rest]; [cbn in nonempty; lia|].
  remember (S (S fuel)) as remaining eqn:remaining_spec.
  cbn [infer_template] in prefix_success. subst remaining. unfold infer_application in prefix_success.
  destruct (when_verified_result _ _ _ prefix_success) as [certificate prefix_found].
  cbn [fst snd] in prefix_found.
  destruct (infer_saturated_application (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
    (search (S (S fuel))) Γ hwΓ rawhead (first :: rest)) as [[t [T hsat]]|] eqn:saturation.
  - injection prefix_found as same. subst prefix.
    exfalso.
    refine (saturated_search_not_function wfΣ hInj hNorm hComparison normalize conversion_budget
      head_fuel guards (S (S fuel)) hwΓ origin (existT _ t (existT _ T hsat))
      saturation _).
    exact (map_squash (fun h => (cumul_typing wfΣ _ Conv _ _ _ h).2) heads).
  - destruct (search (S (S fuel)) Γ hwΓ rawhead) as [initial|] eqn:head_success;
      [|discriminate prefix_found].
    destruct (apply_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize conversion_budget head_fuel
      (search (S (S fuel))) Γ hwΓ rawhead initial (first :: rest))
      as [[t [T hwalked]]|] eqn:walked; [|discriminate prefix_found].
    injection prefix_found as same. subst prefix.
    destruct (answered (apply_append_argument_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads (search (S (S fuel))) hwΓ initial (first :: rest)
      (existT _ t (existT _ T hwalked))
      argument walked heads arguments argument_success))
      as [ordinary [ordinary_success compared]].
    destruct (infer_application_ordinary_complete fuel (rawargs := first :: rest ++ [rawa]) hwΓ canonical ltac:(cbn; lia) origin
      initial head_success ordinary ordinary_success compared) as [result [success subjects]].
    unfold inference_agreement.
    remember (S (S fuel)) as remaining eqn:remaining_spec.
    cbn [infer_template]. subst remaining. rw success.
    exists result. split; [reflexivity|exact subjects].
Qed.

Lemma application_head_nonapp raw (canonical : Ast.isApp raw = false) : application_head raw = raw.
Proof. destruct raw; try reflexivity; discriminate canonical. Qed.

Theorem uniform_reconstruction_general_App {Γ rawf rawa f a na sA sB A B}
    (hwΓ : ∥ wf_local Σ Γ ∥) (shape : application_shape rawf)
    (origin : canonical_global_head Σ Γ (application_head rawf))
    (head_complete : uniform Γ rawf f (tProd na sA sB A B))
    (argument_complete : uniform Γ rawa a A) :
  uniform Γ (Ast.mkApps rawf [rawa]) (tApp na sA sB A B f a) (subst0 [a] B).
Proof.
  destruct head_complete as [head_bound heads].
  destruct argument_complete as [argument_bound arguments].
  exists (S (Nat.max 2 (Nat.max head_bound argument_bound))).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|[|[|fuel]]]; try lia.
  pose proof (origin' := canonical_global_head_transport hwΓ contexts hwΓ' origin).
  destruct (arguments (S (S fuel)) ltac:(lia) Γ' contexts hwΓ')
    as [argument [argument_success argument_agreement]].
  destruct (Ast.isApp rawf) eqn:app.
  - destruct rawf; cbn in app; try discriminate app.
    destruct shape as [canonical nonempty]. cbn [Ast.mkApps].
    cbn [application_head] in origin'.
    rw (application_head_nonapp _ canonical) in origin'.
    eapply search_append_application_complete; try eassumption.
    exact (heads (S (S (S fuel))) ltac:(lia) Γ' contexts hwΓ').
  - rw (application_head_nonapp _ app) in origin'.
    destruct (heads (S (S fuel)) ltac:(lia) Γ' contexts hwΓ')
      as [head [head_success head_agreement]].
    eapply search_single_application_complete; eassumption.
Qed.
End ApplicationCompleteness.

(** This classifier imposes only a syntax restriction. Global heads may occur
    anywhere within the supported binders, casts, and application spines. *)
Fixpoint global_fragment (raw : Ast.term) : bool :=
  match raw with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
  | Ast.tCast t _ A => global_fragment t && global_fragment A
  | Ast.tProd _ A B | Ast.tLambda _ A B => global_fragment A && global_fragment B
  | Ast.tLetIn _ value A body => global_fragment value && global_fragment A && global_fragment body
  | Ast.tApp head args => global_fragment head && List.forallb global_fragment args
  | _ => false
  end.

Lemma global_application_inputs rawf rawa :
  global_fragment (Ast.mkApps rawf [rawa]) = true ->
  global_fragment rawf = true /\ global_fragment rawa = true.
Proof.
  destruct rawf; cbn [Ast.mkApps global_fragment]; rw ?List.forallb_app;
    cbn; repeat rw andb_true_iff; intuition congruence.
Qed.

Section GlobalFragment.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (reads : SortReaderComplete (sq wfΣ) (sq hInj) normalize head_fuel)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).
Local Abbreviation uniform_args :=
  (uniform_argument_reconstruction wfΣ hInj hNorm hComparison normalize conversion_budget head_fuel guards).

Definition global_fragment_reconstruction (j : elaboration_judgment) : Type :=
  match j with
  | ej_infer Γ raw t A | ej_check Γ raw t A =>
      global_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t A
  | ej_sort Γ raw t s =>
      global_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tSort s)
  | ej_product Γ raw t na sA sB A B =>
      global_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tProd na sA sB A B)
  | ej_inductive Γ raw t ind u args =>
      global_fragment raw = true -> ∥ wf_local Σ Γ ∥ -> uniform Γ raw t (tInd ind u args)
  | ej_arguments Γ raws args Δ =>
      List.forallb global_fragment raws = true -> ∥ wf_local Σ Γ ∥ ->
        uniform_args Γ raws args
  | _ => unit
  end.

Theorem annotation_global_fragment_complete {j}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget j) :
  global_fragment_reconstruction j.
Proof.
  induction derivation; cbn [global_fragment_reconstruction global_fragment] in *;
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
  - intros fragment hw. destruct (global_application_inputs rawf rawa fragment)
      as [head_fragment argument_fragment].
    pose proof (typed_head := map_squash (fun p => p.1.1)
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
    exact (annotation_inductive_eta_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c derivation1 derivation2 derivation3 hw).
  - intros fragment hw.
    exact (annotation_constructor_eta_complete wfΣ hInj hNorm hComparison normalize
      conversion_budget head_fuel reads guards d c derivation1 derivation2 derivation3 hw).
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
Qed.

Theorem infer_global_fragment_complete {Γ raw t A}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_infer Γ raw t A)) (supported : global_fragment raw = true) (hwΓ : ∥ wf_local Σ Γ ∥) :
  eventually (fun fuel =>
    {result & (infer_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel Γ hwΓ raw = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_global_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  exact (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ).
Qed.

Theorem check_global_fragment_complete {Γ raw t A s}
    (derivation : annotation_derivation wfΣ hInj hNorm hComparison normalize conversion_budget
      (ej_check Γ raw t A)) (supported : global_fragment raw = true)
    (hwΓ : ∥ wf_local Σ Γ ∥) (expected : ∥ typing Σ Γ A (tSort s) ∥) :
  eventually (fun fuel =>
    {result & (check_template (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) normalize
        conversion_budget head_fuel guards fuel hwΓ raw expected = Some result) *
      ∥ cumulSpec0 typing Σ Γ Conv t result.π1 A ∥}).
Proof.
  destruct (annotation_global_fragment_complete derivation supported hwΓ) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough Γ (map_squash (fun h => cumul_ctx_pb_refl h) hwΓ) hwΓ)
    as [inferred [found agreement]].
  destruct (answered (check_reconstructed_term wfΣ hInj hNorm hComparison normalize
    conversion_budget head_fuel reads expected inferred agreement))
    as [result [checked subjects]].
  exists result. split; [|exact subjects]. unfold check_template. now rw found.
Qed.
End GlobalFragment.

