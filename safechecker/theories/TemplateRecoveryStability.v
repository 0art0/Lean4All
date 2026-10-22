(* Distributed under the terms of the MIT license. *)
(** Fuel beyond the syntax traversal does not change recovered annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch PCUICSafeConversion
  PCUICEqualityDec TemplateMetadataCompleteness TemplateCaseTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma from_some_agrees {X Y} (reading : option X) f g
    (same : forall value found, f value found = g value found) :
  @from_some X Y reading f = from_some reading g.
Proof. destruct reading; cbn; [apply same|reflexivity]. Qed.

Lemma when_verified_agrees {X} test f g
    (same : forall verified, f verified = g verified) :
  @when_verified X test f = when_verified test g.
Proof. destruct test; cbn; [apply same|reflexivity]. Qed.

Section Congruence.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ)
  (left right : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
    option (inferred_term (Σ := Σ) Γ raw)).

Definition recovery_agrees raw := forall Γ hw, left Γ hw raw = right Γ hw raw.

Lemma walk_arguments_agrees fuel Γ hw Δ hΔ raws
    (same : All recovery_agrees raws) :
  walk_arguments wfΣ hInj hNorm hComparison normalize left fuel Γ hw Δ hΔ raws =
  walk_arguments wfΣ hInj hNorm hComparison normalize right fuel Γ hw Δ hΔ raws.
Proof.
  induction fuel as [|fuel ih] in Δ, hΔ, raws, same |- *;
    destruct Δ as [|[na [b|] A s] Δ]; try reflexivity.
  - cbn [walk_arguments]. rw (ih _ _ _ same). reflexivity.
  - destruct raws as [|raw raws]; [reflexivity|]. depelim same.
    cbn [walk_arguments]. rw r.
    destruct (right Γ hw raw) as [inferred|]; [|reflexivity].
    destruct (check_inferred _ _ _ _ _ _ inferred) as [[arg cert]|]; [|reflexivity].
    rw (ih _ _ _ same). reflexivity.
Qed.

Lemma apply_arguments_agrees Γ hw rawf head raws
    (same : All recovery_agrees raws) :
  apply_arguments wfΣ hInj hNorm hComparison normalize left Γ hw rawf head raws =
  apply_arguments wfΣ hInj hNorm hComparison normalize right Γ hw rawf head raws.
Proof.
  induction same as [|raw raws same tail ih] in rawf, head |- *; [reflexivity|].
  cbn [apply_arguments].
  destruct (expose_product _ _ _ head) as [[f [na [sA [sB [A [B cert]]]]]]|]; [|reflexivity].
  rw same. destruct (right Γ hw raw) as [inferred|]; [|reflexivity].
  destruct (check_inferred _ _ _ _ _ _ inferred) as [[arg typed]|]; [|reflexivity].
  rw ih. reflexivity.
Qed.

Lemma infer_saturated_application_agrees Γ hw rawf raws
    (same : All recovery_agrees raws) :
  infer_saturated_application wfΣ hInj hNorm hComparison normalize left Γ hw rawf raws =
  infer_saturated_application wfΣ hInj hNorm hComparison normalize right Γ hw rawf raws.
Proof.
  destruct rawf; try reflexivity; unfold infer_saturated_application; apply from_some_agrees.
  - intros [md id] lookup.
    cbv beta iota zeta. destruct (instance_dec (Σ := Σ) (ind_universes md) u); [|reflexivity].
    rw (walk_arguments_agrees _ _ _ _ _ _ same). reflexivity.
  - intros [[md id] cd] lookup.
    cbv beta iota zeta. destruct (instance_dec (Σ := Σ) (ind_universes md) u); [|reflexivity].
    rw (walk_arguments_agrees _ _ _ _ _ _ same). reflexivity.
Qed.
Lemma variables_agree Δ (same : forall n, recovery_agrees (Ast.tRel n)) :
  All recovery_agrees (map trans (to_extended_list Δ)).
Proof.
  apply Forall_All. apply Forall_map.
  eapply Forall_impl; [exact (to_extended_list_lift_above Δ)|].
  intros t [n [-> bound]]. exact (same n).
Qed.

Lemma infer_inductive_head_agrees Γ hw ind u
    (same : forall n, recovery_agrees (Ast.tRel n)) :
  infer_inductive_head wfΣ hInj hNorm hComparison normalize left Γ hw ind u =
  infer_inductive_head wfΣ hInj hNorm hComparison normalize right Γ hw ind u.
Proof.
  unfold infer_inductive_head. apply from_some_agrees. intros [md id] lookup.
  cbv beta iota zeta. destruct (instance_dec (Σ := Σ) (ind_universes md) u); [|reflexivity].
  rw (walk_arguments_agrees _ _ _ _ _ _ (variables_agree _ same)). reflexivity.
Qed.

Lemma infer_constructor_head_agrees Γ hw ind k u
    (same : forall n, recovery_agrees (Ast.tRel n)) :
  infer_constructor_head wfΣ hInj hNorm hComparison normalize left Γ hw ind k u =
  infer_constructor_head wfΣ hInj hNorm hComparison normalize right Γ hw ind k u.
Proof.
  unfold infer_constructor_head. apply from_some_agrees. intros [[md id] cd] lookup.
  cbv beta iota zeta. destruct (instance_dec (Σ := Σ) (ind_universes md) u); [|reflexivity].
  rw (walk_arguments_agrees _ _ _ _ _ _ (variables_agree _ same)). reflexivity.
Qed.

Lemma infer_application_agrees Γ hw rawf raws
    (head : recovery_agrees rawf) (args : All recovery_agrees raws) :
  infer_application wfΣ hInj hNorm hComparison normalize left Γ hw rawf raws =
  infer_application wfΣ hInj hNorm hComparison normalize right Γ hw rawf raws.
Proof.
  unfold infer_application. apply when_verified_agrees. intro canonical.
  destruct raws as [|arg raws]; [reflexivity|]. cbv beta iota zeta.
  rw (infer_saturated_application_agrees _ _ _ _ args).
  destruct (infer_saturated_application _ _ _ _ _ right Γ hw rawf (arg :: raws))
    as [[t [A cert]]|]; [reflexivity|].
  rw head. destruct (right Γ hw rawf) as [initial|]; [|reflexivity].
  rw (apply_arguments_agrees _ _ _ _ _ args). reflexivity.
Qed.

Lemma infer_projection_agrees Γ hw p raw (same : recovery_agrees raw) :
  infer_projection wfΣ hInj hNorm hComparison normalize left Γ hw p raw =
  infer_projection wfΣ hInj hNorm hComparison normalize right Γ hw p raw.
Proof. unfold infer_projection. rw same. reflexivity. Qed.

Lemma recover_definition_types_agrees Γ hw raws
    (same : All (fun raw => recovery_agrees raw.(TemplateBasicAst.dtype)) raws) :
  recover_definition_types wfΣ normalize left Γ hw raws =
  recover_definition_types wfΣ normalize right Γ hw raws.
Proof.
  induction same as [|raw raws same tail ih]; [reflexivity|].
  cbn [recover_definition_types]. rw same.
  destruct (right Γ hw raw.(TemplateBasicAst.dtype)) as [inferred|]; [|reflexivity].
  destruct (expose_sort _ _ inferred) as [[A [s sorted]]|]; [|reflexivity].
  destruct (Classes.eq_dec (relevance_of_sort s) raw.(TemplateBasicAst.dname).(binder_relevance));
    [|reflexivity]. rw ih. reflexivity.
Qed.

Lemma recover_definition_bodies_agrees Γ hw Ξ hwΞ raws ds types typed
    (same : All (fun raw => recovery_agrees raw.(TemplateBasicAst.dbody)) raws) :
  recover_definition_bodies wfΣ hInj hNorm hComparison normalize left Γ hw Ξ hwΞ raws ds types typed =
  recover_definition_bodies wfΣ hInj hNorm hComparison normalize right Γ hw Ξ hwΞ raws ds types typed.
Proof.
  induction ds as [|d ds ih] in raws, types, typed, same |- *;
    destruct raws as [|raw raws]; try reflexivity.
  depelim same. cbn [recover_definition_bodies]. rw r.
  destruct (right (Γ ,,, Ξ) hwΞ raw.(TemplateBasicAst.dbody)) as [[b [A cert]]|]; [|reflexivity].
  match goal with |- context [check_metadata_inferred _ _ _ _ _ ?sorted ?inferred] =>
    destruct (check_metadata_inferred wfΣ hInj hNorm hComparison normalize sorted inferred)
      as [checked|]; [|reflexivity]
  end.
  rw (ih _ _ _ same). reflexivity.
Qed.

Lemma infer_recursive_agrees guards Γ hw kind raws n
    (types : All (fun raw => recovery_agrees raw.(TemplateBasicAst.dtype)) raws)
    (bodies : All (fun raw => recovery_agrees raw.(TemplateBasicAst.dbody)) raws) :
  infer_recursive wfΣ hInj hNorm hComparison normalize left guards Γ hw kind raws n =
  infer_recursive wfΣ hInj hNorm hComparison normalize right guards Γ hw kind raws n.
Proof.
  unfold infer_recursive. rw (recover_definition_types_agrees _ _ _ types).
  destruct (recover_definition_types _ _ right Γ hw raws) as [[ds cert]|]; [|reflexivity].
  rw (recover_definition_bodies_agrees _ _ _ _ _ _ _ _ bodies). reflexivity.
Qed.
Lemma recover_typed_branches_agrees Γ hw ci md id p ptm i cds raws certificates sorts
    (same : All (fun raw => recovery_agrees raw.(Ast.bbody)) raws) :
  recover_typed_branches wfΣ hInj hNorm hComparison normalize left
    Γ hw ci md id p ptm i cds raws certificates sorts =
  recover_typed_branches wfΣ hInj hNorm hComparison normalize right
    Γ hw ci md id p ptm i cds raws certificates sorts.
Proof.
  induction cds as [|cd cds ih] in i, raws, certificates, same |- *;
    destruct raws as [|raw raws]; try reflexivity.
  depelim same. cbn [recover_typed_branches].
  destruct (split_case_certificates cd cds certificates) as [head rest].
  cbv beta iota zeta.
  destruct computable_eq_dec; [|reflexivity].
  destruct context_names_dec; [|reflexivity].
  match goal with |- context [sorts ?i ?cd ?br ?cached ?hw] =>
    destruct (sorts i cd br cached hw) as [sorted|]; [|reflexivity]
  end.
  rw r.
  match goal with |- context [right ?Γ ?hw ?raw] =>
    destruct (right Γ hw raw) as [[body [A cert]]|]; [|reflexivity]
  end.
  destruct check_metadata_inferred; [|reflexivity].
  rw (ih _ _ _ same). reflexivity.
Qed.

Lemma infer_case_agrees Γ hw ci p c brs
    (scrutinee : recovery_agrees c)
    (parameters : All recovery_agrees p.(Ast.pparams))
    (motive : recovery_agrees p.(Ast.preturn))
    (branches : All (fun raw => recovery_agrees raw.(Ast.bbody)) brs) :
  infer_case wfΣ hInj hNorm hComparison normalize left Γ hw ci p c brs =
  infer_case wfΣ hInj hNorm hComparison normalize right Γ hw ci p c brs.
Proof.
  unfold infer_case. apply from_some_agrees. intros [md id] lookup.
  cbv beta iota zeta. rw scrutinee.
  destruct (right Γ hw c) as [[c' [T typed]]|]; [|reflexivity].
  destruct expose_type_head as [[head exposed]|]; [|reflexivity].
  destruct head; cbv beta iota zeta; try reflexivity.
  destruct computable_eq_dec; [|reflexivity].
  destruct argument_certificates; [|reflexivity].
  destruct instance_dec; [|reflexivity].
  rw (walk_arguments_agrees _ _ _ _ _ _ parameters).
  destruct (walk_arguments _ _ _ _ _ right _ _ _ _ _ _) as [[pars cert]|]; [|reflexivity].
  destruct computable_eq_dec; [|reflexivity].
  destruct context_names_dec; [|reflexivity].
  destruct certify_predicate_context as [hctx|]; [|reflexivity].
  rw motive.
  match goal with |- context [right ?ctx ?proof ?raw] =>
    destruct (right ctx proof raw) as [inferred|]; [|reflexivity]
  end.
  destruct expose_sort as [[ret [s sorted]]|]; [|reflexivity].
  destruct check_case_shape; [|reflexivity].
  destruct argument_certificates; [|reflexivity].
  destruct check_argument_certificates; [|reflexivity].
  destruct check_metadata_inferred; [|reflexivity].
  rw (recover_typed_branches_agrees _ _ _ _ _ _ _ _ _ _ _ _ branches). reflexivity.
Qed.
End Congruence.

Definition recovery_list_depth {X} (depth : X -> nat) (xs : list X) :=
  fold_right (fun x acc => Nat.max (depth x) acc) 0 xs.

Fixpoint recovery_depth (raw : Ast.term) : nat :=
  match raw with
  | Ast.tCast t _ A | Ast.tProd _ t A | Ast.tLambda _ t A =>
      S (Nat.max (recovery_depth t) (recovery_depth A))
  | Ast.tLetIn _ b A t => S (Nat.max (recovery_depth b)
      (Nat.max (recovery_depth A) (recovery_depth t)))
  | Ast.tApp f args => S (Nat.max (recovery_depth f) (recovery_list_depth recovery_depth args))
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ => 2
  | Ast.tCase _ p c brs => S (Nat.max (recovery_depth c)
      (Nat.max (recovery_list_depth recovery_depth p.(Ast.pparams))
        (Nat.max (recovery_depth p.(Ast.preturn))
          (recovery_list_depth (fun br => recovery_depth br.(Ast.bbody)) brs))))
  | Ast.tProj _ c => S (recovery_depth c)
  | Ast.tFix ds _ | Ast.tCoFix ds _ => S (recovery_list_depth
      (fun d => Nat.max (recovery_depth d.(TemplateBasicAst.dtype))
        (recovery_depth d.(TemplateBasicAst.dbody))) ds)
  | _ => 1
  end.

Lemma recovery_depth_positive raw : 0 < recovery_depth raw.
Proof. destruct raw; cbn; lia. Qed.

Lemma recovery_list_depth_bound {X} (depth : X -> nat) xs bound :
  recovery_list_depth depth xs <= bound -> All (fun x => depth x <= bound) xs.
Proof.
  induction xs as [|x xs ih]; intro enough; [constructor|].
  change (Nat.max (depth x) (recovery_list_depth depth xs) <= bound) in enough.
  constructor; [lia|apply ih; lia].
Qed.

Section Stability.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (normalize : annotated_head_exposure Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation search := (infer_template wfΣ hInj hNorm hComparison normalize guards).

Theorem infer_template_stable bound : forall raw, recovery_depth raw <= bound ->
  forall lower upper, bound <= lower -> bound <= upper -> forall Γ hw,
  search lower Γ hw raw = search upper Γ hw raw.
Proof.
  induction bound as [|bound ih]; intros raw depth lower upper low up Γ hw.
  { pose proof (recovery_depth_positive raw). lia. }
  destruct lower as [|lower], upper as [|upper]; try lia.
  assert (related : forall child, recovery_depth child <= bound ->
      recovery_agrees (search lower) (search upper) child).
  { intros child small Γ' hw'. apply (ih child small); lia. }
  assert (related_list : forall (X : Type) (get : X -> Ast.term) xs,
      recovery_list_depth (fun x => recovery_depth (get x)) xs <= bound ->
      All (fun x => recovery_agrees (search lower) (search upper) (get x)) xs).
  { intros X get xs enough. eapply All_impl;
      [exact (recovery_list_depth_bound _ _ _ enough)|].
    intros x small. exact (related _ small). }
  destruct raw; cbn [recovery_depth] in depth;
    cbn [infer_template]; try reflexivity.
  - rw (related raw2 ltac:(lia)).
    destruct (search upper Γ hw raw2) as [inferred|]; [|reflexivity].
    destruct (expose_sort _ _ inferred) as [[A [s cert]]|]; [|reflexivity].
    rw (related raw1 ltac:(lia)). reflexivity.
  - rw (related raw1 ltac:(lia)).
    destruct (search upper Γ hw raw1) as [inferred|]; [|reflexivity].
    destruct (expose_sort _ _ inferred) as [[A [s cert]]|]; [|reflexivity].
    destruct Classes.eq_dec; [|reflexivity].
    rw (related raw2 ltac:(lia)). reflexivity.
  - rw (related raw1 ltac:(lia)).
    destruct (search upper Γ hw raw1) as [inferred|]; [|reflexivity].
    destruct (expose_sort _ _ inferred) as [[A [s cert]]|]; [|reflexivity].
    destruct Classes.eq_dec; [|reflexivity].
    rw (related raw2 ltac:(lia)). reflexivity.
  - rw (related raw2 ltac:(lia)).
    destruct (search upper Γ hw raw2) as [inferred|]; [|reflexivity].
    destruct (expose_sort _ _ inferred) as [[A [s cert]]|]; [|reflexivity].
    destruct Classes.eq_dec; [|reflexivity].
    rw (related raw1 ltac:(lia)).
    destruct (search upper Γ hw raw1) as [value|]; [|reflexivity].
    destruct check_inferred as [[b typed]|]; [|reflexivity].
    rw (related raw3 ltac:(lia)). reflexivity.
  - apply infer_application_agrees.
    + apply related. lia.
    + exact (related_list _ (fun x => x) args ltac:(change (recovery_list_depth recovery_depth args <= bound); lia)).
  - rw (infer_saturated_application_agrees wfΣ hInj hNorm hComparison normalize
      (search lower) (search upper) Γ hw _ [] All_nil).
    rw (infer_inductive_head_agrees wfΣ hInj hNorm hComparison normalize
      (search lower) (search upper) Γ hw _ _ ltac:(intro n; apply related; cbn; lia)).
    reflexivity.
  - rw (infer_saturated_application_agrees wfΣ hInj hNorm hComparison normalize
      (search lower) (search upper) Γ hw _ [] All_nil).
    rw (infer_constructor_head_agrees wfΣ hInj hNorm hComparison normalize
      (search lower) (search upper) Γ hw _ _ _ ltac:(intro n; apply related; cbn; lia)).
    reflexivity.
  - apply infer_case_agrees.
    + apply related. lia.
    + exact (related_list _ (fun x => x) (Ast.pparams type_info) ltac:(change (recovery_list_depth recovery_depth (Ast.pparams type_info) <= bound); lia)).
    + apply related. lia.
    + exact (related_list _ Ast.bbody branches ltac:(lia)).
  - apply infer_projection_agrees. apply related. lia.
  - apply (infer_recursive_agrees _ _ _ _ _ _ _ _ _ _ Fix).
    + eapply All_impl; [exact (recovery_list_depth_bound
        (fun d => Nat.max (recovery_depth d.(TemplateBasicAst.dtype))
          (recovery_depth d.(TemplateBasicAst.dbody))) mfix bound ltac:(lia))|].
      intros d enough. cbn beta in enough. apply related. lia.
    + eapply All_impl; [exact (recovery_list_depth_bound
        (fun d => Nat.max (recovery_depth d.(TemplateBasicAst.dtype))
          (recovery_depth d.(TemplateBasicAst.dbody))) mfix bound ltac:(lia))|].
      intros d enough. cbn beta in enough. apply related. lia.
  - apply (infer_recursive_agrees _ _ _ _ _ _ _ _ _ _ CoFix).
    + eapply All_impl; [exact (recovery_list_depth_bound
        (fun d => Nat.max (recovery_depth d.(TemplateBasicAst.dtype))
          (recovery_depth d.(TemplateBasicAst.dbody))) mfix bound ltac:(lia))|].
      intros d enough. cbn beta in enough. apply related. lia.
    + eapply All_impl; [exact (recovery_list_depth_bound
        (fun d => Nat.max (recovery_depth d.(TemplateBasicAst.dtype))
          (recovery_depth d.(TemplateBasicAst.dbody))) mfix bound ltac:(lia))|].
      intros d enough. cbn beta in enough. apply related. lia.
Qed.
End Stability.
