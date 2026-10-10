(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From Equations.Prop Require Import DepElim.
(** * Recursive fuel for structural normalization tasks

    Recursive list calls obtain bounds by induction on computational
    certificates. The generic theorem exposes type and term leaf obligations.
    For well-typed inputs, the certified variant derives type bounds from
    term bounds. Recursive tails use the induction hypothesis. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICLiftSubst PCUICCases PCUICWfUniverses PCUICGlobalEnv PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import PCUICNormalization
  PCUICNormalizationProperties PCUICNormalizationCompleteness
  PCUICSafeConversionView TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section RecursiveFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition query_fuel_bound q : Type :=
  {fuel : nat & {result : normalization_output (Σ := Σ) q &
    run_normalization (sq wfΣ) guards fuel q = Some result}}.

(** A successful entry point keeps the type and term calls at the same fuel,
    with exactly the type certificate used as the term task's index. *)
Definition type_term_fuel_bound Γ t A s : Type :=
  {fuel : nat & {nA : normal_form & {hA : deep_type Σ Γ A nA s &
    {n : normal_form & {hn : deep_normal Σ Γ t n A nA s &
      (run_normalization (sq wfΣ) guards fuel (task_type Γ A s) = Some (existT _ nA hA)) *
      (run_normalization (sq wfΣ) guards fuel (task_term Γ t A nA s hA) = Some (existT _ n hn))}}}}}.

Lemma normalize_with_fuel_bound Γ t A s :
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None} ->
  type_term_fuel_bound Γ t A s.
Proof.
  intros [fuel succeeds]. unfold normalize_with_fuel in succeeds.
  destruct (run_normalization (sq wfΣ) guards fuel (task_type Γ A s))
    as [[nA hA]|] eqn:ty; [|contradiction].
  destruct (run_normalization (sq wfΣ) guards fuel (task_term Γ t A nA s hA))
    as [[n hn]|] eqn:tm; [|contradiction].
  exists fuel, nA, hA, n, hn. split; assumption.
Defined.

Lemma query_fuel_bound_of_success q fuel :
  run_normalization (sq wfΣ) guards fuel q <> None -> query_fuel_bound q.
Proof.
  intro succeeds.
  destruct (run_normalization (sq wfΣ) guards fuel q) as [result|] eqn:computed;
    [exists fuel, result; exact computed|contradiction].
Defined.

Local Ltac promote_bound fuel success :=
  lazymatch type of success with
  | run_normalization ?env ?gs ?old ?q = Some ?result =>
    let later := fresh "later" in
    assert (later : run_normalization env gs fuel q = Some result)
      by (exact (run_normalization_extends wfΣ gs old fuel
        ltac:(unfold fuel; lia) q result success));
    clear success; rename later into success
  end.

Context
  (type_leaves : forall Γ A nA s requested,
    deep_type Σ Γ A nA s -> normal_sort_eqb Σ s requested = true ->
    query_fuel_bound (task_type Γ A requested))
  (term_leaves : forall Γ t n A nA s requested,
    deep_normal Σ Γ t n A nA s -> normal_sort_eqb Σ s requested = true ->
    {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A requested <> None}).

Definition structural_fuel_statement j : Type :=
  match j with
  | nj_args Γ args Δ _ => query_fuel_bound (task_args Γ args Δ)
  | nj_context Γ Δ _ => query_fuel_bound (task_context Γ Δ)
  | nj_mfix Γ Ξ ds _ => query_fuel_bound (task_mfix Γ Ξ ds)
  | nj_branches Γ ci md id p k ctors brs _ =>
      query_fuel_bound (task_branches Γ ci md id p k ctors brs)
  | nj_spine Γ h T args _ _ => forall hint,
      query_fuel_bound (task_spine Γ h T args hint)
  | _ => unit
  end.

Lemma structural_normalization_fuel j (cert : normal_derivation Σ j) :
  structural_fuel_statement j.
Proof.
  induction cert; cbn [structural_fuel_statement] in *; try exact tt.
  - intro hint. exists 1, (existT _ nfNil (existT _ T (dn_spine_nil Σ Γ h T))).
    reflexivity.
  - intro hint.
    destruct (type_leaves _ _ _ _ _ cert1 e)
      as [incomingFuel [[mT hmT] incoming]].
    destruct (normalize_with_fuel_bound _ _ _ _
      (term_leaves _ _ _ _ _ _ _ cert4 (normal_sort_eqb_refl Σ _)))
      as [argumentFuel [mA [hmA [marg [hmarg [domain argument]]]]]].
    destruct (type_leaves _ _ _ _ _ cert3 (normal_sort_eqb_refl Σ _))
      as [codomainFuel [[mB hmB] codomain]].
    destruct (IHcert5 hint) as [tailFuel [[margs [U htail]] tail]].
    pose (fuel := (incomingFuel + argumentFuel + codomainFuel + tailFuel)%nat).
    promote_bound fuel incoming. promote_bound fuel domain.
    promote_bound fuel argument. promote_bound fuel codomain. promote_bound fuel tail.
    assert (equal : normal_form_eqb Σ mT
      (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) mA mB) = true).
    { destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert1 hmT)
        as [incomingEq incomingSort].
      destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert2 hmA)
        as [domainEq domainSort].
      destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert3 hmB)
        as [codomainEq codomainSort].
      eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact incomingEq|].
      eapply normal_form_eqb_trans; [exact e1|].
      cbn [normal_form_eqb].
      rw eqb_refl !normal_sort_eqb_refl domainEq codomainEq. reflexivity. }
    apply (query_fuel_bound_of_success _ (S fuel)).
    change (normalize_spine (run_normalization (sq wfΣ) guards fuel) Γ h T (a :: args) hint <> None).
    unfold normalize_spine.
    destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) a.(aa_name).(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw incoming domain codomain.
    apply verified_not_none; [exact equal|].
    intro witness. rw argument tail. discriminate.
  - exists 1, (existT _ nfNil (dn_args_nil Σ Γ)). reflexivity.
  - destruct (normalize_with_fuel_bound _ _ _ _
      (term_leaves _ _ _ _ _ _ _ cert2 (normal_sort_eqb_refl Σ _)))
      as [entryFuel [mA [hmA [ma [hma [domain argument]]]]]].
    destruct IHcert3 as [tailFuel [[margs htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel argument. promote_bound fuel tail.
    apply (query_fuel_bound_of_success _ (S fuel)).
    change (normalize_arguments (run_normalization (sq wfΣ) guards fuel)
      Γ (a :: args) (vass na s A :: Δ) <> None).
    cbn [normalize_arguments vass].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw domain argument tail. discriminate.
  - destruct IHcert as [fuel [[margs htail] tail]].
    apply (query_fuel_bound_of_success _ (S fuel)).
    change (normalize_arguments (run_normalization (sq wfΣ) guards fuel)
      Γ args (vdef na s b A :: Δ) <> None).
    cbn [normalize_arguments vdef].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail. discriminate.
  - exists 1, (existT _ nfNil (dn_context_nil Σ Γ)). reflexivity.
  - destruct (type_leaves _ _ _ _ _ cert2 (normal_sort_eqb_refl Σ _))
      as [entryFuel [[mA hmA] domain]].
    destruct IHcert1 as [tailFuel [[mctx htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel tail.
    apply (query_fuel_bound_of_success _ (S fuel)).
    change (normalize_context (run_normalization (sq wfΣ) guards fuel)
      Γ (vass na s A :: Δ) <> None).
    cbn [normalize_context vass].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail domain. discriminate.
  - destruct (normalize_with_fuel_bound _ _ _ _
      (term_leaves _ _ _ _ _ _ _ cert3 (normal_sort_eqb_refl Σ _)))
      as [entryFuel [mA [hmA [mb [hmb [domain body]]]]]].
    destruct IHcert1 as [tailFuel [[mctx htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel body. promote_bound fuel tail.
    apply (query_fuel_bound_of_success _ (S fuel)).
    change (normalize_context (run_normalization (sq wfΣ) guards fuel)
      Γ (vdef na s b A :: Δ) <> None).
    cbn [normalize_context vdef].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail domain body. discriminate.
  - exists 1, (existT _ nfNil (dn_branches_nil Σ Γ ci mdecl idecl p k)). reflexivity.
  - destruct (normalize_with_fuel_bound _ _ _ _
      (term_leaves _ _ _ _ _ _ _ cert3 e))
      as [entryFuel [mA [hmA [mb [hmb [domain body]]]]]].
    destruct IHcert1 as [contextFuel [[mctx hctx] ctx]].
    destruct IHcert4 as [tailFuel [[mbrs htail] tail]].
    pose (fuel := (entryFuel + contextFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel body.
    promote_bound fuel ctx. promote_bound fuel tail.
    apply (query_fuel_bound_of_success _ (S fuel)).
    change (normalize_branches (run_normalization (sq wfΣ) guards fuel)
      Γ ci mdecl idecl p k (cdecl :: ctors) (br :: brs) <> None).
    unfold normalize_branches.
    destruct (context_names_dec br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl))
      as [valid|invalid]; [|contradiction].
    rw ctx domain body tail. discriminate.
  - exists 1, (existT _ nfNil (dn_mfix_nil Σ Γ Ξ)). reflexivity.
  - destruct (type_leaves _ _ _ _ _ cert1 (normal_sort_eqb_refl Σ _))
      as [typeFuel [[mty hmty] declaredType]].
    destruct (normalize_with_fuel_bound _ _ _ _
      (term_leaves _ _ _ _ _ _ _ cert2 (normal_sort_eqb_refl Σ _)))
      as [bodyFuel [mlift [hmlift [mb [hmb [liftedType body]]]]]].
    destruct IHcert3 as [tailFuel [[mds htail] tail]].
    pose (fuel := (typeFuel + bodyFuel + tailFuel)%nat).
    promote_bound fuel declaredType. promote_bound fuel liftedType.
    promote_bound fuel body. promote_bound fuel tail.
    apply (query_fuel_bound_of_success _ (S fuel)).
    change (normalize_mfix (run_normalization (sq wfΣ) guards fuel) Γ Ξ (d :: ds) <> None).
    unfold normalize_mfix.
    match goal with
    | |- context [@Classes.eq_dec ?ty ?instance ?left ?right] =>
      destruct (@Classes.eq_dec ty instance left right) as [valid|invalid];
        [|contradiction]
    end.
    rw declaredType liftedType body tail. discriminate.
Defined.

Corollary arguments_recursive_fuel Γ args Δ n (cert : deep_args Σ Γ args Δ n) :
  query_fuel_bound (task_args Γ args Δ).
Proof. exact (structural_normalization_fuel _ cert). Defined.

Corollary context_recursive_fuel Γ Δ n (cert : deep_context Σ Γ Δ n) :
  query_fuel_bound (task_context Γ Δ).
Proof. exact (structural_normalization_fuel _ cert). Defined.

Corollary mfix_recursive_fuel Γ Ξ ds n (cert : deep_mfix Σ Γ Ξ ds n) :
  query_fuel_bound (task_mfix Γ Ξ ds).
Proof. exact (structural_normalization_fuel _ cert). Defined.

Corollary branches_recursive_fuel Γ ci md id p k ctors brs n
    (cert : deep_branches Σ Γ ci md id p k ctors brs n) :
  query_fuel_bound (task_branches Γ ci md id p k ctors brs).
Proof. exact (structural_normalization_fuel _ cert). Defined.

Corollary spine_recursive_fuel Γ h T args n T' hint
    (cert : deep_spine Σ Γ h T args n T') :
  query_fuel_bound (task_spine Γ h T args hint).
Proof. exact (structural_normalization_fuel _ cert hint). Defined.
End RecursiveFuel.

Section TypeFromTerm.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Definition sort_form_shape_statement j : Type :=
  match j with
  | nj_type_whnf Γ A n sr => forall s, n = nfSort s ->
      (A = tSort s) * (normal_sort_eqb Σ sr (Sort.super s) = true)
  | nj_neutral Γ t n A sr => forall s, n = nfSort s -> False
  | _ => unit
  end.

Lemma sort_form_shape_certificate j (cert : normal_derivation Σ j) :
  sort_form_shape_statement j.
Proof.
  induction cert; cbn [sort_form_shape_statement] in *; try exact tt;
    try (intros r impossible; discriminate impossible); try assumption.
  - intros r same. inversion same; subst. split; [reflexivity|assumption].
  - intros r same. exfalso. exact (IHcert2 r same).
Qed.

Lemma verified_success_input {X : Type} test (next : test = true -> option X) :
  when_verified test next <> None ->
  {witness : test = true & next witness <> None}.
Proof.
  unfold when_verified. destruct test; cbn; intro succeeds;
    [exists eq_refl; exact succeeds|contradiction].
Defined.

Lemma observed_success_transfer {I A B : Type} (P : I -> Type)
    input (left : forall x, P x -> option A) (right : forall x, P x -> option B)
    (witness : P input) :
  (forall x evidence, left x evidence <> None -> right x evidence <> None) ->
  left input witness <> None -> right input witness <> None.
Proof. intros transfer succeeds. exact (transfer input witness succeeds). Qed.

Local Ltac inspect_success_transfer input succeeds :=
  lazymatch type of succeeds with ?F ?witness <> None =>
    let abstracted := eval pattern input at 1 in F in
    lazymatch abstracted with ?fn ?arg =>
      lazymatch goal with |- ?F' witness <> None =>
        let abstracted' := eval pattern input at 1 in F' in
        lazymatch abstracted' with ?fn' ?arg' =>
          eapply observed_success_transfer with (left := fn) (right := fn');
          [let observed := fresh "observed" in
            let evidence := fresh "evidence" in
            let success := fresh "success" in
            intros observed evidence success;
            clear succeeds; rename success into succeeds; destruct observed
          |exact succeeds]
        end
      end
    end
  end.

Lemma normalize_type_neutral_from_term worker Γ t s
    (hSort : deep_type_whnf Σ Γ (tSort s) (nfSort s) (Sort.super s)) :
  wf_sort Σ s ->
  normalize_term_neutral (sq wfΣ) worker Γ t (tSort s) (nfSort s) (Sort.super s) hSort <> None ->
  normalize_type_neutral worker Γ t s <> None.
Proof.
  intros sorted succeeds.
  unfold normalize_term_neutral in succeeds. cbn [non_eta_type] in succeeds.
  destruct (worker (task_neutral Γ t (Sort.super s)))
    as [[n T S nT hn hT]|] eqn:neutral; [|contradiction].
  destruct (verified_success_input _ _ succeeds) as [sorts rest].
  destruct (verified_success_input _ _ rest) as [forms done].
  destruct nT; cbn [normal_form_eqb] in forms; try discriminate forms.
  destruct (sort_form_shape_certificate _ hT _ eq_refl) as [shape typeSort].
  subst T.
  unfold normalize_type_neutral.
  destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid];
    [|contradiction].
  rw neutral.
  apply verified_not_none; [exact typeSort|].
  intro sortWitness.
  apply verified_not_none; [exact forms|].
  intro termWitness. discriminate.
Qed.

Lemma normalize_type_head_from_term_sort worker Γ t s
    (hSort : deep_type_whnf Σ Γ (tSort s) (nfSort s) (Sort.super s)) :
  wf_sort Σ s ->
  normalize_term_sort (sq wfΣ) worker Γ t s (Sort.super s) hSort <> None ->
  normalize_type_head worker Γ t s <> None.
Proof.
  intros sorted succeeds.
  destruct t; cbn [normalize_term_sort normalize_type_head] in succeeds |- *;
    try (eapply normalize_type_neutral_from_term; [exact sorted|exact succeeds]).
  - destruct (decide_reflected (wf_sort_reflect Σ (s := u))) as [valid|invalid];
      [|contradiction].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid'|invalid'];
      [|contradiction].
    destruct (verified_success_input _ _ succeeds) as [equal rest].
    apply verified_not_none; [exact equal|].
    intro witness. discriminate.
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid];
      [|contradiction].
    destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance))
      as [relevant|invalid]; [|contradiction].
    destruct (verified_success_input _ _ succeeds) as [sorts rest].
    apply verified_not_none; [exact sorts|].
    intro witness.
    destruct (worker (task_type Γ t1 sA)) as [[nA hA]|]; [|contradiction].
    destruct (worker (task_type (Γ ,, vass na sA t1) t2 sB))
      as [[nB hB]|]; [discriminate|contradiction].
  - inspect_success_transfer (lookup_inductive Σ ind) succeeds;
      [|contradiction].
    destruct p as [md id]. cbn in succeeds |- *.
    destruct (instance_dec (Σ := Σ) md.(ind_universes) ui) as [instance|invalid];
      [|contradiction].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [valid|invalid];
      [|contradiction].
    destruct (verified_success_input _ _ succeeds) as [sorts rest].
    apply verified_not_none; [exact sorts|].
    intro witness.
    destruct (worker (task_args Γ args (List.rev (ind_telescope md id ui))))
      as [[nargs hargs]|]; [discriminate|contradiction].
Qed.
Lemma normalize_type_from_nonproof_sort_term worker Γ A s nA
    (hA : deep_type Σ Γ (tSort s) nA (Sort.super s))
    (nonproof : Sort.is_sprop (Sort.super s) = false) :
  wf_sort Σ s ->
  normalize_nonproof_term (sq wfΣ) guards worker Γ A (tSort s) nA (Sort.super s) hA nonproof <> None ->
  normalize_type worker Γ A s <> None.
Proof.
  intros sorted succeeds. unfold normalize_nonproof_term in succeeds.
  destruct (type_head Γ _ _ _ hA) as [T [red normal]].
  depelim red.
  assert (endpoint : T = tSort s).
  { exact (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ red1 red2
      (dn_red_refl Σ Γ (tSort s)) (dn_whnf_sort Σ Γ s)). }
  subst T. depelim normal.
  - unfold normalize_type.
    destruct (worker (task_head Γ A)) as [head|]; [|contradiction].
    cbn [normalize_term_head normalize_term_head_certificate] in succeeds.
    assert (termHead : normalize_term_sort (sq wfΣ) worker Γ head.(head_term) s
        (Sort.super s) (dn_type_sort Σ Γ s (Sort.super s) w w0 e) <> None).
    { destruct (normalize_term_sort (sq wfΣ) worker Γ head.(head_term) s
        (Sort.super s) (dn_type_sort Σ Γ s (Sort.super s) w w0 e));
        [discriminate|contradiction]. }
    pose proof (normalize_type_head_from_term_sort worker Γ head.(head_term) s
      (dn_type_sort Σ Γ s (Sort.super s) w w0 e) sorted termHead) as typeHead.
    destruct (normalize_type_head worker Γ head.(head_term) s) as [[n normal]|];
      [discriminate|contradiction].
  - exfalso.
    match goal with neutral : normal_derivation _ (nj_whne _ (tSort _)) |- _ =>
      pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral) as invalid;
      discriminate invalid
    end.
Qed.

Lemma run_type_from_sort_term fuel Γ A s nA
    (hA : deep_type Σ Γ (tSort s) nA (Sort.super s)) :
  wf_sort Σ s ->
  run_normalization (sq wfΣ) guards fuel
    (task_term Γ A (tSort s) nA (Sort.super s) hA) <> None ->
  run_normalization (sq wfΣ) guards fuel (task_type Γ A s) <> None.
Proof.
  intros sorted succeeds.
  destruct fuel as [|fuel]; [contradiction|].
  change (normalize_type (run_normalization (sq wfΣ) guards fuel) Γ A s <> None).
  destruct s; cbn [run_normalization normalization_step normalize_term Sort.super] in succeeds.
  all: eapply normalize_type_from_nonproof_sort_term; [exact sorted|exact succeeds].
Qed.

(** Normalizing a type as a term at its sort supplies the type task's bound
    at the same fuel. No independent type termination premise is needed. *)
Lemma type_fuel_from_normalizing_sort_term Γ A s :
  wf_sort Σ s ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ A (tSort s) (Sort.super s) <> None} ->
  query_fuel_bound wfΣ guards (task_type Γ A s).
Proof.
  intros sorted bound.
  destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _ bound)
    as [fuel [nA [hA [n [hn [typeSuccess termSuccess]]]]]].
  apply (query_fuel_bound_of_success wfΣ guards _ fuel).
  apply (run_type_from_sort_term fuel Γ A s nA hA sorted).
  rw termSuccess. discriminate.
Defined.
Corollary proof_fuel_from_normalizing_type Γ t A :
  wf_sort Σ sSProp ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ A
    (tSort sSProp) (Sort.super sSProp) <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A sSProp <> None}.
Proof.
  intros sorted bound.
  destruct (type_fuel_from_normalizing_sort_term Γ A sSProp sorted bound)
    as [fuel [result success]].
  apply (normalization_termination_proof wfΣ guards Γ t A).
  exists fuel. rw success. discriminate.
Defined.
End TypeFromTerm.

Section NeutralBaseFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma neutral_direct_step_none Γ t :
  whne Σ Γ t -> direct_head_step (Σ := Σ) Γ t = None.
Proof.
  intro neutral.
  destruct (direct_head_step (Σ := Σ) Γ t) as [[u step]|]; [|reflexivity].
  exfalso. eapply (PCUICDeepNormalDeterminism.deep_whnf_nostep wfΣ
    (dn_whnf_ne Σ Γ t neutral)); exact step.(shallow_derivation).
Qed.

Lemma rel_head_fuel Γ i decl :
  nth_error Γ i = Some decl -> decl.(decl_body) = None ->
  query_fuel_bound wfΣ guards (task_head Γ (tRel i)).
Proof.
  intros lookup assumption.
  destruct decl as [na [body|] A s]; [discriminate assumption|].
  assert (neutral : whne Σ Γ (tRel i)).
  { apply dn_whne_rel. rw lookup. reflexivity. }
  pose proof (neutral_direct_step_none Γ _ neutral) as direct.
  apply (query_fuel_bound_of_success wfΣ guards _ 1).
  change (normalize_head (run_normalization (sq wfΣ) guards 0) Γ (tRel i) <> None).
  unfold normalize_head. rw direct. cbn.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error Γ i) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn)
        (observed := Some (vass na s A));
      [exact lookup|intro evidence]
    end
  end.
  discriminate.
Defined.

Lemma opaque_head_fuel Γ c u decl :
  declared_constant Σ c decl -> decl.(cst_body) = None ->
  query_fuel_bound wfΣ guards (task_head Γ (tConst c u)).
Proof.
  intros declared opaque.
  pose proof (neutral_direct_step_none Γ _
    (dn_whne_const Σ Γ c u decl declared opaque)) as direct.
  assert (lookup : lookup_constant Σ c = Some decl).
  { apply declared_constant_lookup_gen.
    exact (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  apply (query_fuel_bound_of_success wfΣ guards _ 1).
  change (normalize_head (run_normalization (sq wfΣ) guards 0) Γ (tConst c u) <> None).
  unfold normalize_head. rw direct. cbn.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_constant Σ c) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some decl);
      [exact lookup|intro evidence]
    end
  end.
  cbn.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern decl.(cst_body) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := None);
      [exact opaque|intro bodyEvidence]
    end
  end.
  discriminate.
Defined.

(** An assumption's declared sort determines the type query; the caller's
    hint does not add a recursive obligation. *)
Lemma neutral_rel_fuel_from_type Γ i decl hint :
  nth_error Γ i = Some decl -> decl.(decl_body) = None ->
  query_fuel_bound wfΣ guards
    (task_type Γ (lift0 (S i) decl.(decl_type)) decl.(decl_sort)) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tRel i) hint).
Proof.
  intros lookup assumption [fuel [[nA hA] typeSuccess]].
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tRel i) hint <> None).
  unfold normalize_neutral. cbn [isFixApp head]. cbn.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error Γ i) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some decl);
      [exact lookup|intro evidence]
    end
  end.
  cbn.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern decl.(decl_body) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := None);
      [exact assumption|intro bodyEvidence]
    end
  end.
  cbn. rw typeSuccess. discriminate.
Defined.

Lemma neutral_const_fuel_from_type Γ c u decl hint :
  declared_constant Σ c decl -> decl.(cst_body) = None ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  query_fuel_bound wfΣ guards (task_type Γ decl.(cst_type)@[u] hint) ->
  query_fuel_bound wfΣ guards (task_neutral Γ (tConst c u) hint).
Proof.
  intros declared opaque instance [fuel [[nA hA] typeSuccess]].
  assert (lookup : lookup_constant Σ c = Some decl).
  { apply declared_constant_lookup_gen.
    exact (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared). }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  change (normalize_neutral guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tConst c u) hint <> None).
  unfold normalize_neutral. cbn [isFixApp head]. cbn.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (lookup_constant Σ c) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := Some decl);
      [exact lookup|intro evidence]
    end
  end.
  cbn.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern decl.(cst_body) at 1 in F in
    lazymatch abstracted with ?fn ?input =>
      eapply observed_not_none with (next := fn) (observed := None);
      [exact opaque|intro bodyEvidence]
    end
  end.
  cbn.
  destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [valid|invalid];
    [|contradiction].
  rw typeSuccess. discriminate.
Defined.
End NeutralBaseFuel.

Section NeutralTermFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

(** The type certificate already records its head. Only the term's head
    and neutral queries contribute recursive fuel at this boundary. *)
Lemma nonproof_neutral_term_fuel Γ t u A A' nA s
    (typeRed : deep_red_type Σ Γ A A' s)
    (typeNormal : deep_type_whnf Σ Γ A' nA s) :
  Sort.is_sprop s = false ->
  whred Σ Γ t u -> whne Σ Γ u ->
  typing Σ Γ u A' -> typing Σ Γ A' (tSort s) ->
  (match A' with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall i ui args md id, A' = tInd i ui args ->
    declared_inductive Σ i md id -> eta_record id = false) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_neutral Γ u s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nA s (dn_type_red Σ Γ A A' nA s typeRed typeNormal)).
Proof.
  intros nonproof red neutral typed sorted nonproduct nonrecord
    [headFuel [head headSuccess]] [neutralFuel [result neutralSuccess]].
  pose (fuel := (headFuel + neutralFuel)%nat).
  assert (headLater : run_normalization (sq wfΣ) guards fuel (task_head Γ t) = Some head).
  { exact (run_normalization_extends wfΣ guards headFuel fuel
      ltac:(unfold fuel; lia) _ _ headSuccess). }
  assert (neutralLater : run_normalization (sq wfΣ) guards fuel
      (task_neutral Γ u s) = Some result).
  { exact (run_normalization_extends wfΣ guards neutralFuel fuel
      ltac:(unfold fuel; lia) _ _ neutralSuccess). }
  assert (endpoint : head.(head_term) = u).
  { eapply run_normalization_head_endpoint;
      [exact red|exact (dn_whnf_ne Σ Γ u neutral)|exact headLater]. }
  assert (succeeds : normalize_nonproof_term (sq wfΣ) guards
      (run_normalization (sq wfΣ) guards fuel) Γ t A nA s
      (dn_type_red Σ Γ A A' nA s typeRed typeNormal) nonproof <> None).
  { unfold normalize_nonproof_term.
    cbn [type_head normalized_type_head_certificate].
    rw headLater.
    destruct head as [v reduction normal cache]. cbn in endpoint |- *.
    subst v.
    pose proof (normalize_term_head_neutral_typed_success wfΣ guards hNorm hInj hComparison
      (run_normalization (sq wfΣ) guards fuel) Γ u A' nA s typeNormal normal result
      neutral typed sorted nonproduct nonrecord neutralLater) as complete.
    destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
      Γ u A' nA s typeNormal normal) as [[n certificate]|];
      [discriminate|contradiction]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
  destruct s; [discriminate nonproof| |].
  all: assert (canonical : nonproof = eq_refl)
    by (apply UIP_dec; decide equality).
  all: rw canonical in succeeds; exact succeeds.
Defined.

Corollary rel_term_fuel Γ i decl A A' nA s
    (typeRed : deep_red_type Σ Γ A A' s)
    (typeNormal : deep_type_whnf Σ Γ A' nA s) :
  nth_error Γ i = Some decl -> decl.(decl_body) = None ->
  Sort.is_sprop s = false ->
  typing Σ Γ (tRel i) A' -> typing Σ Γ A' (tSort s) ->
  (match A' with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall ind u args md id, A' = tInd ind u args ->
    declared_inductive Σ ind md id -> eta_record id = false) ->
  query_fuel_bound wfΣ guards
    (task_type Γ (lift0 (S i) decl.(decl_type)) decl.(decl_sort)) ->
  query_fuel_bound wfΣ guards
    (task_term Γ (tRel i) A nA s (dn_type_red Σ Γ A A' nA s typeRed typeNormal)).
Proof.
  intros lookup assumption nonproof typed sorted nonproduct nonrecord bound.
  eapply nonproof_neutral_term_fuel;
    [exact nonproof|apply dn_red_refl| |exact typed|exact sorted|
     exact nonproduct|exact nonrecord| |].
  - apply dn_whne_rel. rw lookup. cbn. rw assumption. reflexivity.
  - exact (rel_head_fuel wfΣ guards Γ i decl lookup assumption).
  - exact (neutral_rel_fuel_from_type wfΣ guards Γ i decl s lookup assumption bound).
Defined.

Corollary opaque_term_fuel Γ c u decl A A' nA s
    (typeRed : deep_red_type Σ Γ A A' s)
    (typeNormal : deep_type_whnf Σ Γ A' nA s) :
  declared_constant Σ c decl -> decl.(cst_body) = None ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  Sort.is_sprop s = false ->
  typing Σ Γ (tConst c u) A' -> typing Σ Γ A' (tSort s) ->
  (match A' with tProd _ _ _ _ _ => False | _ => True end) ->
  (forall ind ui args md id, A' = tInd ind ui args ->
    declared_inductive Σ ind md id -> eta_record id = false) ->
  query_fuel_bound wfΣ guards (task_type Γ decl.(cst_type)@[u] s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ (tConst c u) A nA s
      (dn_type_red Σ Γ A A' nA s typeRed typeNormal)).
Proof.
  intros declared opaque instance nonproof typed sorted nonproduct nonrecord bound.
  eapply nonproof_neutral_term_fuel;
    [exact nonproof|apply dn_red_refl| |exact typed|exact sorted|
     exact nonproduct|exact nonrecord| |].
  - exact (dn_whne_const Σ Γ c u decl declared opaque).
  - exact (opaque_head_fuel wfΣ guards Γ c u decl declared opaque).
  - exact (neutral_const_fuel_from_type wfΣ guards Γ c u decl s
      declared opaque instance bound).
Defined.
End NeutralTermFuel.

Section TypeFuelFromTermCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (hInj : Property1 Σ).


Context
  (term_bounds : forall Γ t n A nA s requested,
    deep_normal Σ Γ t n A nA s -> normal_sort_eqb Σ s requested = true ->
    {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A requested <> None}).

Lemma typed_type_fuel_from_term_bounds Γ A n s
    (cert : deep_type Σ Γ A n s) r :
  typing Σ Γ A (tSort r) ->
  query_fuel_bound wfΣ guards (task_type Γ A s).
Proof.
  intro typed.
  apply (type_fuel_from_normalizing_sort_term wfΣ guards Γ A s
    (computed_type_sort_wf _ cert)).
  exact (term_bounds Γ A n (tSort s) (nfSort s) (Sort.super s) (Sort.super s)
    (computational_type_as_sort_term wfΣ hInj Γ A n s cert r typed)
    (normal_sort_eqb_refl Σ (Sort.super s))).
Defined.

(** Requests at an equal, valid sort use the same term-bound hypothesis;
    they do not need a separate type-bound hypothesis. *)
Lemma typed_type_fuel_at_sort_from_term_bounds Γ A n s
    (cert : deep_type Σ Γ A n s) r requested :
  typing Σ Γ A (tSort r) ->
  wf_sort Σ requested -> normal_sort_eqb Σ s requested = true ->
  query_fuel_bound wfΣ guards (task_type Γ A requested).
Proof.
  intros typed valid equal.
  exact (typed_type_fuel_from_term_bounds Γ A n requested
    (computational_type_at_sort Γ A n s cert requested valid equal) r typed).
Defined.
Local Ltac promote_bound fuel success :=
  lazymatch type of success with
  | run_normalization ?env ?gs ?old ?q = Some ?result =>
    let later := fresh "later" in
    assert (later : run_normalization env gs fuel q = Some result)
      by (exact (run_normalization_extends wfΣ gs old fuel
        ltac:(unfold fuel; lia) q result success));
    clear success; rename later into success
  end.


Definition structural_typing_certificate j : Type :=
  match j with
  | nj_args Γ args Δ n => TypingCertificates.deep_args Σ Γ args Δ n
  | nj_context Γ Δ n => TypingCertificates.deep_context Σ Γ Δ n
  | nj_mfix Γ Ξ ds n => TypingCertificates.deep_mfix Σ Γ Ξ ds n
  | nj_branches Γ ci md id p k ctors brs n =>
      TypingCertificates.deep_branches Σ Γ ci md id p k ctors brs n
  | nj_spine Γ h T args n T' => TypingCertificates.deep_spine Σ Γ h T args n T'
  | _ => unit
  end.

(** On typing-certified structural inputs, type leaves follow from term
    bounds. Recursive tails still use induction on the computational
    certificate; no structural termination hypothesis is needed. *)
Lemma certified_structural_normalization_fuel j (cert : normal_derivation Σ j) :
  structural_typing_certificate j ->
  structural_fuel_statement wfΣ guards j.
Proof.
  induction cert; intro certified; cbn [structural_fuel_statement structural_typing_certificate] in *; try exact tt.
  - intro hint. exists 1, (existT _ nfNil (existT _ T (dn_spine_nil Σ Γ h T))).
    reflexivity.
  - intro hint. depelim certified;
      repeat match goal with E : ?x = ?y |- _ =>
        lazymatch type of x with normal_form => inversion E; subst; clear E end
      end.
    match goal with ht : typing Σ Γ h T |- _ =>
      destruct (@annotated_typing_boundary cf Σ wfΣ Γ h T ht) as [r incomingTyped]
    end.
    destruct (typed_type_fuel_at_sort_from_term_bounds Γ T nT sT cert1 r
      (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)) incomingTyped
      (wf_sort_product (computed_type_sort_wf _ cert2)
        (computed_type_sort_wf _ cert3)) e)
      as [incomingFuel [[mT hmT] incoming]].
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (term_bounds _ _ _ _ _ _ _ cert4 (normal_sort_eqb_refl Σ _)))
      as [argumentFuel [mA [hmA [marg [hmarg [domain argument]]]]]].
    destruct (typed_type_fuel_from_term_bounds _ _ _ _ cert3 _
      ltac:(eapply TypingCertificates.deep_type_has_type; eassumption))
      as [codomainFuel [[mB hmB] codomain]].
    destruct (IHcert5 ltac:(assumption) hint) as [tailFuel [[margs [U htail]] tail]].
    pose (fuel := (incomingFuel + argumentFuel + codomainFuel + tailFuel)%nat).
    promote_bound fuel incoming. promote_bound fuel domain.
    promote_bound fuel argument. promote_bound fuel codomain. promote_bound fuel tail.
    assert (equal : normal_form_eqb Σ mT
      (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) mA mB) = true).
    { destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert1 hmT)
        as [incomingEq incomingSort].
      destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert2 hmA)
        as [domainEq domainSort].
      destruct (PCUICDeepNormalDeterminism.deep_type_unique wfΣ cert3 hmB)
        as [codomainEq codomainSort].
      eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact incomingEq|].
      eapply normal_form_eqb_trans; [exact e1|].
      cbn [normal_form_eqb].
      rw eqb_refl !normal_sort_eqb_refl domainEq codomainEq. reflexivity. }
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_spine (run_normalization (sq wfΣ) guards fuel) Γ h T (a :: args) hint <> None).
    unfold normalize_spine.
    destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) a.(aa_name).(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw incoming domain codomain.
    apply verified_not_none; [exact equal|].
    intro witness. rw argument tail. discriminate.
  - exists 1, (existT _ nfNil (dn_args_nil Σ Γ)). reflexivity.
  - depelim certified;
      repeat match goal with E : ?x = ?y |- _ =>
        lazymatch type of x with normal_form => inversion E; subst; clear E end
      end.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (term_bounds _ _ _ _ _ _ _ cert2 (normal_sort_eqb_refl Σ _)))
      as [entryFuel [mA [hmA [ma [hma [domain argument]]]]]].
    destruct (IHcert3 ltac:(assumption)) as [tailFuel [[margs htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel argument. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_arguments (run_normalization (sq wfΣ) guards fuel)
      Γ (a :: args) (vass na s A :: Δ) <> None).
    cbn [normalize_arguments vass].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw domain argument tail. discriminate.
  - depelim certified;
      repeat match goal with E : ?x = ?y |- _ =>
        lazymatch type of x with normal_form => inversion E; subst; clear E end
      end. destruct (IHcert ltac:(assumption)) as [fuel [[margs htail] tail]].
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_arguments (run_normalization (sq wfΣ) guards fuel)
      Γ args (vdef na s b A :: Δ) <> None).
    cbn [normalize_arguments vdef].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail. discriminate.
  - exists 1, (existT _ nfNil (dn_context_nil Σ Γ)). reflexivity.
  - depelim certified;
      repeat match goal with E : ?x = ?y |- _ =>
        lazymatch type of x with normal_form => inversion E; subst; clear E end
      end.
    destruct (typed_type_fuel_from_term_bounds _ _ _ _ cert2 _
      ltac:(eapply TypingCertificates.deep_type_has_type; eassumption))
      as [entryFuel [[mA hmA] domain]].
    destruct (IHcert1 ltac:(assumption)) as [tailFuel [[mctx htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_context (run_normalization (sq wfΣ) guards fuel)
      Γ (vass na s A :: Δ) <> None).
    cbn [normalize_context vass].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail domain. discriminate.
  - depelim certified;
      repeat match goal with E : ?x = ?y |- _ =>
        lazymatch type of x with normal_form => inversion E; subst; clear E end
      end.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (term_bounds _ _ _ _ _ _ _ cert3 (normal_sort_eqb_refl Σ _)))
      as [entryFuel [mA [hmA [mb [hmb [domain body]]]]]].
    destruct (IHcert1 ltac:(assumption)) as [tailFuel [[mctx htail] tail]].
    pose (fuel := (entryFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel body. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_context (run_normalization (sq wfΣ) guards fuel)
      Γ (vdef na s b A :: Δ) <> None).
    cbn [normalize_context vdef].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
      as [valid|invalid]; [|contradiction].
    rw tail domain body. discriminate.
  - exists 1, (existT _ nfNil (dn_branches_nil Σ Γ ci mdecl idecl p k)). reflexivity.
  - depelim certified;
      repeat match goal with E : ?x = ?y |- _ =>
        lazymatch type of x with normal_form => inversion E; subst; clear E end
      end.
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (term_bounds _ _ _ _ _ _ _ cert3 e))
      as [entryFuel [mA [hmA [mb [hmb [domain body]]]]]].
    destruct (IHcert1 ltac:(assumption)) as [contextFuel [[mctx hctx] ctx]].
    destruct (IHcert4 ltac:(assumption)) as [tailFuel [[mbrs htail] tail]].
    pose (fuel := (entryFuel + contextFuel + tailFuel)%nat).
    promote_bound fuel domain. promote_bound fuel body.
    promote_bound fuel ctx. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_branches (run_normalization (sq wfΣ) guards fuel)
      Γ ci mdecl idecl p k (cdecl :: ctors) (br :: brs) <> None).
    unfold normalize_branches.
    destruct (context_names_dec br.(bcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl))
      as [valid|invalid]; [|contradiction].
    rw ctx domain body tail. discriminate.
  - exists 1, (existT _ nfNil (dn_mfix_nil Σ Γ Ξ)). reflexivity.
  - depelim certified;
      repeat match goal with E : ?x = ?y |- _ =>
        lazymatch type of x with normal_form => inversion E; subst; clear E end
      end.
    destruct (typed_type_fuel_from_term_bounds _ _ _ _ cert1 _
      ltac:(eapply TypingCertificates.deep_type_has_type; eassumption))
      as [typeFuel [[mty hmty] declaredType]].
    destruct (normalize_with_fuel_bound wfΣ guards _ _ _ _
      (term_bounds _ _ _ _ _ _ _ cert2 (normal_sort_eqb_refl Σ _)))
      as [bodyFuel [mlift [hmlift [mb [hmb [liftedType body]]]]]].
    destruct (IHcert3 ltac:(assumption)) as [tailFuel [[mds htail] tail]].
    pose (fuel := (typeFuel + bodyFuel + tailFuel)%nat).
    promote_bound fuel declaredType. promote_bound fuel liftedType.
    promote_bound fuel body. promote_bound fuel tail.
    apply (query_fuel_bound_of_success wfΣ guards _ (S fuel)).
    change (normalize_mfix (run_normalization (sq wfΣ) guards fuel) Γ Ξ (d :: ds) <> None).
    unfold normalize_mfix.
    match goal with
    | |- context [@Classes.eq_dec ?ty ?instance ?left ?right] =>
      destruct (@Classes.eq_dec ty instance left right) as [valid|invalid];
        [|contradiction]
    end.
    rw declaredType liftedType body tail. discriminate.
Defined.
Corollary typed_context_recursive_fuel Γ Δ n
    (cert : deep_context Σ Γ Δ n) :
  wf_local Σ (Γ ,,, Δ) ->
  query_fuel_bound wfΣ guards (task_context Γ Δ).
Proof.
  intro local.
  apply (certified_structural_normalization_fuel _ cert).
  exact (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj cert local).
Defined.

Corollary typed_mfix_recursive_fuel Γ Ξ ds n
    (cert : deep_mfix Σ Γ Ξ ds n) :
  wf_local Σ (Γ ,,, Ξ) ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  All (on_def_body (lift_typing1 (typing Σ)) Ξ Γ) ds ->
  query_fuel_bound wfΣ guards (task_mfix Γ Ξ ds).
Proof.
  intros local types bodies.
  apply (certified_structural_normalization_fuel _ cert).
  exact (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj cert local types bodies).
Defined.

Corollary typed_spine_recursive_fuel Γ h T args n T' U hint
    (cert : deep_spine Σ Γ h T args n T') :
  typing Σ Γ (mkApps h args) U -> typing Σ Γ h T ->
  query_fuel_bound wfΣ guards (task_spine Γ h T args hint).
Proof.
  intros application head.
  apply (certified_structural_normalization_fuel _ cert).
  exact (snd (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj cert U application head)).
Defined.

Corollary typed_arguments_recursive_fuel Γ args Δ n
    (cert : deep_args Σ Γ args Δ n) :
  PCUICComputationalNormalCertification.ComputationalCertification.certification_args_typing
    (Σ := Σ) Γ args Δ ->
  query_fuel_bound wfΣ guards (task_args Γ args Δ).
Proof.
  intro arguments.
  apply (certified_structural_normalization_fuel _ cert).
  exact (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj cert arguments).
Defined.

Corollary arguments_recursive_fuel_of_ctx_inst Γ args Δ n
    (cert : deep_args Σ Γ args Δ n) :
  wf_local Σ (Γ ,,, List.rev Δ) -> ctx_inst (typing Σ) Γ args Δ ->
  query_fuel_bound wfΣ guards (task_args Γ args Δ).
Proof.
  intros local arguments.
  apply (typed_arguments_recursive_fuel Γ args Δ n cert).
  pose proof (PCUICComputationalNormalCertification.ComputationalCertification.certification_args_typing_of_ctx_inst
    wfΣ (Ξ := List.rev Δ) (args := args) local) as certify.
  rw List.rev_involutive in certify. exact (certify arguments).
Defined.

Corollary typed_branches_recursive_fuel Γ ci md id p k ctors brs n
    (cert : deep_branches Σ Γ ci md id p k ctors brs n) :
  PCUICComputationalNormalComparison.ComputationalComparison.comp_branch_typings
    (Σ := Σ) Γ ci md id p (case_predicate_term ci md id p) k ctors brs ->
  query_fuel_bound wfΣ guards (task_branches Γ ci md id p k ctors brs).
Proof.
  intro branches.
  apply (certified_structural_normalization_fuel _ cert).
  exact (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification
    wfΣ hInj cert branches).
Defined.
End TypeFuelFromTermCertificates.
