(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
(** * Fuel for deep term normalization *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalFormEquality.
From MetaRocq.SafeChecker Require Import PCUICNormalization PCUICNormalizationProperties
  PCUICNormalizationCompleteness PCUICNormalizationFuel PCUICNormalizationHeadFuel PCUICNormalizationTypeFuel.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TermFuel.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** A spine's result type is read off the weak-head forms of its incoming
    types, which are unique. Normalizing its arguments does not change it. *)
Lemma computational_spine_result_type Γ h T args n A
    (reference : deep_spine Σ Γ h T args n A) :
  forall m B, deep_spine Σ Γ h T args m B -> B = A.
Proof.
  induction args in h, T, n, A, reference |- *.
  - intros m B other. depelim reference. depelim other. reflexivity.
  - intros m B other. depelim reference. depelim other.
    match goal with
    | r : normal_derivation _ (nj_red_type _ _ (tProd ?n1 ?a1 ?b1 ?A1 ?B1) _),
      r' : normal_derivation _ (nj_red_type _ _ (tProd ?n2 ?a2 ?b2 ?A2 ?B2) _) |- _ =>
      tryif unify B1 B2 then fail else
      pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ r _ _ r')
        as same; noconf same
    | _ => idtac
    end.
    eapply IHargs; eassumption.
Qed.

(** Every computational term certificate contains enough information to
    reconstruct a normalization of its stored type. *)
Definition normal_type_certificate_statement j : Type :=
  match j with
  | nj_normal Γ _ _ A nA s => deep_type Σ Γ A nA s
  | nj_normal_whnf Γ _ _ A nA s => deep_type_whnf Σ Γ A nA s
  | _ => unit
  end.

Lemma computational_normal_type_certificate j (cert : normal_derivation Σ j) :
  normal_type_certificate_statement j.
Proof.
  induction cert; cbn [normal_type_certificate_statement] in *; try exact tt.
  all: eauto using dn_type_red, dn_type_prod.
  all: econstructor; eassumption.
Defined.

(** Computational checks at a neutral term use the normalized type form,
    independently of the certificate that establishes it. *)
Lemma normalize_term_neutral_certificate (worker : normalization_worker (Σ := Σ))
    Γ t A nA s (left right : deep_type_whnf Σ Γ A nA s) :
  normalize_term_neutral (sq wfΣ) worker Γ t A nA s left <> None ->
  normalize_term_neutral (sq wfΣ) worker Γ t A nA s right <> None.
Proof.
  unfold normalize_term_neutral. intro succeeds.
  destruct (non_eta_type (sq wfΣ) A) as [[nonprod nonrecord]|]; [|contradiction].
  destruct (worker (task_neutral Γ t s)) as [[n T S nT hn hT]|]; [|contradiction].
  destruct (verified_success_input _ _ succeeds) as [sorts checked].
  apply verified_not_none; [exact sorts|intro sortWitness].
  destruct (verified_success_input _ _ checked) as [forms completed].
  apply verified_not_none; [exact forms|intro typeWitness]. discriminate.
Qed.

Local Ltac copy_certificate_inspect input succeeds :=
  lazymatch type of succeeds with ?F ?witness <> None =>
    let abstracted := eval pattern input at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      lazymatch goal with |- ?F' witness <> None =>
        let abstracted' := eval pattern input at 1 in F' in
        lazymatch abstracted' with ?fn1 ?input1 =>
          eapply observed_success_transfer with (left := fn0) (right := fn1);
          [let observed := fresh "observed" in let evidence := fresh "evidence" in
            let nextSuccess := fresh "nextSuccess" in
            intros observed evidence nextSuccess; clear succeeds;
            rename nextSuccess into succeeds; destruct observed|exact succeeds]
        end
      end
    end
  end.

Local Ltac copy_certificate_checks worker succeeds :=
  repeat first [solve [exact succeeds] | solve [discriminate succeeds] | solve [discriminate] |
    progress cbn beta iota zeta in * |
    lazymatch type of succeeds with
    | when_verified ?test ?next <> None =>
      let check := fresh "check" in let nextSuccess := fresh "nextSuccess" in
      destruct (verified_success_input test next succeeds) as [check nextSuccess];
      apply verified_not_none; [exact check|intro]; clear succeeds; rename nextSuccess into succeeds
    end |
    multimatch type of succeeds with
    | context [worker ?q] => destruct (worker q) as [result|]
    end |
    match goal with result : sigT _ |- _ => destruct result end |
    match type of succeeds with
    | context [if ?test then _ else _] => destruct test
    | context [let (_, _) := ?pair in _] => destruct pair
    | context [match ?test with Specif.left _ => _ | Specif.right _ => _ end] => destruct test
    end |
    lazymatch type of succeeds with
    | context [eta_record ?idecl] => copy_certificate_inspect (eta_record idecl) succeeds
    | context [lookup_inductive ?env ?i] => copy_certificate_inspect (lookup_inductive env i) succeeds
    | context [lookup_constructor ?env ?i ?k] => copy_certificate_inspect (lookup_constructor env i k) succeeds
    | context [nth_error ?items ?idx] => copy_certificate_inspect (nth_error items idx) succeeds
    | context [decompose_app ?term] => copy_certificate_inspect (decompose_app term) succeeds
    | context [eq_rect_r _ _ ?e] => destruct e
    end].

Lemma normalize_term_sort_certificate (worker : normalization_worker (Σ := Σ))
    Γ t S U (left right : deep_type_whnf Σ Γ (tSort S) (nfSort S) U) :
  normalize_term_sort (sq wfΣ) worker Γ t S U left <> None ->
  normalize_term_sort (sq wfΣ) worker Γ t S U right <> None.
Proof.
  destruct t; cbn [normalize_term_sort]; try apply normalize_term_neutral_certificate.
  all: intro succeeds; unfold normalize_term_sort in *; copy_certificate_checks worker succeeds.
Qed.

Lemma normalize_term_cofix_certificate (worker : normalization_worker (Σ := Σ))
    Γ ds idx args i u params md id nI s declared declared' noteta noteta'
    (left right : deep_type_whnf Σ Γ (tInd i u params) nI s) :
  normalize_term_cofix guards worker Γ ds idx args i u params md id nI s declared noteta left <> None ->
  normalize_term_cofix guards worker Γ ds idx args i u params md id nI s declared' noteta' right <> None.
Proof.
  intro succeeds. unfold normalize_term_cofix in *. copy_certificate_checks worker succeeds.
Qed.

Lemma normalize_term_ind_other_certificate (worker : normalization_worker (Σ := Σ))
    Γ t i u params md id nI s declared declared' noteta noteta'
    (left right : deep_type_whnf Σ Γ (tInd i u params) nI s) :
  normalize_term_ind_other (sq wfΣ) guards worker Γ t i u params md id nI s declared noteta left <> None ->
  normalize_term_ind_other (sq wfΣ) guards worker Γ t i u params md id nI s declared' noteta' right <> None.
Proof.
  intro succeeds. unfold normalize_term_ind_other in *.
  copy_certificate_checks worker succeeds.
  apply (transport_option_not_none (fun node =>
    {n & deep_normal_whnf Σ Γ node n (tInd i u params) nI s})).
  apply (transport_option_not_none_inverse (fun node =>
    {n & deep_normal_whnf Σ Γ node n (tInd i u params) nI s}) _ _ evidence _) in succeeds.
  destruct t0; cbn in *.
  all: first [eapply normalize_term_neutral_certificate with (left := left); exact succeeds|
    eapply normalize_term_cofix_certificate with (left := left); exact succeeds].
Qed.

Lemma normalize_term_ind_certificate (worker : normalization_worker (Σ := Σ))
    Γ t i u params md id nI s declared declared' normal normal'
    (left right : deep_type_whnf Σ Γ (tInd i u params) nI s) :
  normalize_term_ind (sq wfΣ) guards worker Γ t i u params md id nI s declared left normal <> None ->
  normalize_term_ind (sq wfΣ) guards worker Γ t i u params md id nI s declared' right normal' <> None.
Proof.
  intro succeeds. unfold normalize_term_ind in *.
  copy_certificate_checks worker succeeds.
  all: destruct t; cbn in *; try (eapply normalize_term_ind_other_certificate with (left := left); exact succeeds).
  all: copy_certificate_checks worker succeeds.
  all: try (first [eapply normalize_term_neutral_certificate with (left := left); exact succeeds|
    eapply normalize_term_cofix_certificate with (left := left); exact succeeds]).
  exact (normalize_term_cofix_certificate worker Γ mfix idx [] i u params md id nI s
    declared declared' evidence evidence left right succeeds).
Qed.

Definition worker_term_certificate_compatible (worker : normalization_worker (Σ := Σ)) : Type :=
  forall Γ t A nA s (left right : deep_type Σ Γ A nA s),
    worker (task_term Γ t A nA s left) <> None ->
    worker (task_term Γ t A nA s right) <> None.

Lemma normalize_term_function_certificate (worker : normalization_worker (Σ := Σ))
    (compatible : worker_term_certificate_compatible worker)
    Γ f na sa sb A B S nA nB normal normal' sorted sorted' rel rel' sorts sorts'
    (hA hA' : deep_type Σ Γ A nA sa)
    (hB hB' : deep_type Σ (Γ ,, vass na sa A) B nB sb) :
  normalize_term_function worker Γ f na sa sb A B S nA nB normal sorted rel sorts hA hB <> None ->
  normalize_term_function worker Γ f na sa sb A B S nA nB normal' sorted' rel' sorts' hA' hB' <> None.
Proof.
  unfold normalize_term_function. intro succeeds.
  assert (source : worker (task_term (Γ ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B nB sb hB) <> None).
  { destruct (worker (task_term (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B nB sb hB));
      [discriminate|contradiction]. }
  pose proof (compatible _ _ _ _ _ hB hB' source) as target.
  destruct (worker (task_term (Γ ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B nB sb hB'))
    as [[nf cert]|]; [discriminate|contradiction].
Qed.

Local Lemma normal_form_syntax_eq_dec (x y : normal_form) : {x = y} + {x <> y}.
Proof. decide equality; apply Classes.eq_dec. Defined.

Lemma normalize_term_head_certificate_compatible (worker : normalization_worker (Σ := Σ))
    (compatible : worker_term_certificate_compatible worker)
    Γ t A nA s (left right : deep_type_whnf Σ Γ A nA s)
    (normal normal' : whnf Σ Γ t) :
  normalize_term_head (sq wfΣ) guards worker Γ t A nA s left normal <> None ->
  normalize_term_head (sq wfΣ) guards worker Γ t A nA s right normal' <> None.
Proof.
  intro succeeds. depelim left; depelim right.
  all: try match goal with proof : @eq normal_form _ _ |- _ => inversion proof; subst end.
  all: try match goal with proof : @eq normal_form ?nf ?nf |- _ =>
    assert (canonical : proof = eq_refl) by (apply UIP_dec; apply normal_form_syntax_eq_dec);
    subst proof; cbn in H; subst right0
  end.
  all: cbn [normalize_term_head normalize_term_head_certificate] in *.
  all: try solve [match goal with
    | neutral : normal_derivation _ (nj_whne _ ?term) |- _ =>
      pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ neutral) as impossible;
      discriminate impossible
    end].
  all: try solve [eapply normalize_term_sort_certificate; exact succeeds].
  all: try solve [eapply normalize_term_neutral_certificate; exact succeeds].
  all: try solve [eapply normalize_term_function_certificate; [exact compatible|exact succeeds]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)) as [sameMd sameId].
  subst mdecl0 idecl0.
  exact (normalize_term_ind_certificate worker Γ t i u args mdecl idecl _ s d d0 normal normal'
    (dn_type_ind Σ Γ i u args mdecl idecl s nargs0 d c w e left)
    (dn_type_ind Σ Γ i u args mdecl idecl s nargs0 d0 c0 w0 e0 right) succeeds).
Qed.

(** At fixed syntax, sort, and normal form, termination is independent of
    which type certificate is supplied to the term task. *)
Lemma run_normalization_term_certificate_compatible fuel :
  worker_term_certificate_compatible (run_normalization (sq wfΣ) guards fuel).
Proof.
  induction fuel as [|fuel IH]; unfold worker_term_certificate_compatible in *;
    intros Γ t A nA s left right succeeds; [exfalso; apply succeeds; reflexivity|].
  destruct s as [| |level]; [discriminate| |].
  all: cbn [run_normalization normalization_step normalize_term] in succeeds |- *.
  all: unfold normalize_nonproof_term in succeeds |- *.
  all: destruct (type_head Γ A nA _ left) as [B [leftRed leftNormal]].
  all: destruct (type_head Γ A nA _ right) as [C [rightRed rightNormal]].
  all: pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ
    _ leftRed _ _ rightRed) as endpoint; subst C.
  all: destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ t)) as [head|]; [|contradiction].
  all: assert (source : normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ head.(head_term) B nA _ leftNormal head.(head_normal) <> None)
    by (destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
      Γ head.(head_term) B nA _ leftNormal head.(head_normal)); [discriminate|contradiction]).
  all: pose proof (normalize_term_head_certificate_compatible (run_normalization (sq wfΣ) guards fuel)
    IH Γ head.(head_term) B nA _ leftNormal rightNormal head.(head_normal) head.(head_normal) source)
    as target.
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ head.(head_term) B nA _ rightNormal head.(head_normal)) as [[nf cert]|];
    [discriminate|contradiction].
Qed.

(** Reducing the stored type leaves its normalized head unchanged. *)
Lemma computational_type_heads_after_reduction Γ A B C D s
    (red : deep_red_type Σ Γ A B s)
    (left : deep_red_type Σ Γ A C s)
    (right : deep_red_type Σ Γ B D s) : C = D.
Proof.
  depelim red. depelim right.
  exact (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ left _ _
    (dn_red_type Σ Γ A D s
      (PCUICDeepNormalDeterminism.whred_trans red1 right1) right2)).
Qed.

Lemma run_normalization_term_reduced_type_compatible fuel Γ t A B nA s
    (red : deep_red_type Σ Γ A B s)
    (left : deep_type Σ Γ A nA s) (right : deep_type Σ Γ B nA s) :
  run_normalization (sq wfΣ) guards fuel (task_term Γ t B nA s right) <> None ->
  run_normalization (sq wfΣ) guards fuel (task_term Γ t A nA s left) <> None.
Proof.
  intro succeeds. destruct fuel as [|fuel]; [exfalso; apply succeeds; reflexivity|].
  destruct s as [| |level]; [discriminate| |].
  all: cbn [run_normalization normalization_step normalize_term] in succeeds |- *.
  all: unfold normalize_nonproof_term in succeeds |- *.
  all: destruct (type_head Γ A nA _ left) as [C [leftRed leftNormal]].
  all: destruct (type_head Γ B nA _ right) as [D [rightRed rightNormal]].
  all: pose proof (computational_type_heads_after_reduction Γ A B C D _
    red leftRed rightRed) as endpoint; subst D.
  all: destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ t)) as [head|]; [|contradiction].
  all: assert (source : normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ head.(head_term) C nA _ rightNormal head.(head_normal) <> None)
    by (destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
      Γ head.(head_term) C nA _ rightNormal head.(head_normal)); [discriminate|contradiction]).
  all: pose proof (normalize_term_head_certificate_compatible (run_normalization (sq wfΣ) guards fuel)
    (run_normalization_term_certificate_compatible fuel) Γ head.(head_term) C nA _
    rightNormal leftNormal head.(head_normal) head.(head_normal) source) as target.
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ head.(head_term) C nA _ leftNormal head.(head_normal)) as [[nf cert]|];
    [discriminate|contradiction].
Qed.

Lemma term_fuel_before_type_reduction Γ t A B nA s
    (red : deep_red_type Σ Γ A B s)
    (left : deep_type Σ Γ A nA s) (right : deep_type Σ Γ B nA s) :
  query_fuel_bound wfΣ guards (task_term Γ t B nA s right) ->
  query_fuel_bound wfΣ guards (task_term Γ t A nA s left).
Proof.
  intros [fuel [result success]]. apply (query_fuel_bound_of_success wfΣ guards _ fuel).
  apply (run_normalization_term_reduced_type_compatible fuel Γ t A B nA s red left right).
  rw success. discriminate.
Defined.

Lemma term_fuel_change_certificate Γ t A nA s
    (left right : deep_type Σ Γ A nA s) :
  query_fuel_bound wfΣ guards (task_term Γ t A nA s left) ->
  query_fuel_bound wfΣ guards (task_term Γ t A nA s right).
Proof.
  intros [fuel [result success]]. apply (query_fuel_bound_of_success wfΣ guards _ fuel).
  apply (run_normalization_term_certificate_compatible fuel Γ t A nA s left right).
  rw success. discriminate.
Defined.

Lemma term_fuel_from_entry_and_type_cache Γ t A nA s
    (cache : deep_type Σ Γ A nA s) cacheFuel :
  run_normalization (sq wfΣ) guards cacheFuel (task_type Γ A s) = Some (existT _ nA cache) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None} ->
  query_fuel_bound wfΣ guards (task_term Γ t A nA s cache).
Proof.
  intros cached entry.
  destruct (normalize_with_fuel_bound wfΣ guards Γ t A s entry)
    as [fuel [mA [computed [nf [cert [typeSuccess termSuccess]]]]]].
  pose (more := Nat.max cacheFuel fuel).
  pose proof (run_normalization_extends wfΣ guards cacheFuel more (Nat.le_max_l _ _)
    _ _ cached) as cacheLater.
  pose proof (run_normalization_extends wfΣ guards fuel more (Nat.le_max_r _ _)
    _ _ typeSuccess) as typeLater.
  assert (same : existT (fun form => deep_type Σ Γ A form s) mA computed = existT _ nA cache).
  { rw cacheLater in typeLater. congruence. }
  pose proof (f_equal (@projT1 normal_form (fun form => deep_type Σ Γ A form s)) same) as forms.
  cbn in forms. subst mA.
  apply (term_fuel_change_certificate Γ t A nA s computed cache).
  exists fuel, (existT _ nf cert). exact termSuccess.
Defined.

(** Type queries before and after reduction use the same head computation.
    Their cached forms therefore agree as syntax, including at larger fuel. *)
Lemma computed_type_caches_after_reduction fuel Γ A B nA nB s
    (red : deep_red_type Σ Γ A B s)
    (left : deep_type Σ Γ A nA s) (right : deep_type Σ Γ B nB s) :
  run_normalization (sq wfΣ) guards fuel (task_type Γ A s) = Some (existT _ nA left) ->
  run_normalization (sq wfΣ) guards fuel (task_type Γ B s) = Some (existT _ nB right) ->
  nA = nB.
Proof.
  intros leftSuccess rightSuccess. destruct fuel as [|fuel]; [discriminate|].
  change (normalize_type (run_normalization (sq wfΣ) guards fuel) Γ A s = Some (existT _ nA left))
    in leftSuccess.
  change (normalize_type (run_normalization (sq wfΣ) guards fuel) Γ B s = Some (existT _ nB right))
    in rightSuccess.
  unfold normalize_type in leftSuccess, rightSuccess.
  destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ A)) as [headA|]
    eqn:headASuccess; [|discriminate].
  destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ B)) as [headB|]
    eqn:headBSuccess; [|discriminate].
  depelim red.
  assert (endpointA : headA.(head_term) = B).
  { eapply run_normalization_head_endpoint; [exact red1|exact red2|exact headASuccess]. }
  assert (endpointB : headB.(head_term) = B).
  { eapply run_normalization_head_endpoint;
      [apply dn_red_refl|exact red2|exact headBSuccess]. }
  destruct headA as [C reductionA normalA sourceA], headB as [D reductionB normalB sourceB].
  cbn in endpointA, endpointB, leftSuccess, rightSuccess. subst C D.
  destruct (normalize_type_head (run_normalization (sq wfΣ) guards fuel) Γ B s)
    as [[form cert]|]; [|discriminate].
  pose proof (f_equal (fun out => option_map (@projT1 normal_form _) out) leftSuccess) as sameA.
  pose proof (f_equal (fun out => option_map (@projT1 normal_form _) out) rightSuccess) as sameB.
  cbn in sameA, sameB. congruence.
Qed.

Lemma entry_fuel_before_type_reduction Γ t A B s
    (red : deep_red_type Σ Γ A B s) :
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t B s <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros [typeFuel [[nA hA] typeSuccess]] entry.
  destruct (normalize_with_fuel_bound wfΣ guards Γ t B s entry)
    as [bodyFuel [nB [hB [nf [cert [bodyType bodyTerm]]]]]].
  pose (fuel := Nat.max typeFuel bodyFuel).
  pose proof (run_normalization_extends wfΣ guards typeFuel fuel (Nat.le_max_l _ _)
    _ _ typeSuccess) as typeLater.
  pose proof (run_normalization_extends wfΣ guards bodyFuel fuel (Nat.le_max_r _ _)
    _ _ bodyType) as bodyTypeLater.
  pose proof (computed_type_caches_after_reduction fuel Γ A B nA nB s
    red hA hB typeLater bodyTypeLater) as forms. subst nB.
  destruct (term_fuel_before_type_reduction Γ t A B nA s red hA hB
    (existT _ bodyFuel (existT _ (existT _ nf cert) bodyTerm)))
    as [termFuel [[result normal] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s nA hA
    result normal typeSuccess termSuccess). discriminate.
Defined.

(** A terminating head reduction transfers the remaining term computation
    from its endpoint to its source. *)
Lemma term_fuel_before_head_reduction Γ t u A nA s
    (hA : deep_type Σ Γ A nA s) :
  whred Σ Γ t u -> whnf Σ Γ u ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_term Γ u A nA s hA) ->
  query_fuel_bound wfΣ guards (task_term Γ t A nA s hA).
Proof.
  intros red normal [headFuel [head headSuccess]] [bodyFuel [[nf cert] bodySuccess]].
  pose (fuel := Nat.max headFuel bodyFuel).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel (Nat.le_max_l _ _)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards bodyFuel (Datatypes.S fuel)
    ltac:(unfold fuel; lia) _ _ bodySuccess) as bodyLater.
  assert (endpoint : head.(head_term) = u).
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: cbn [run_normalization normalization_step normalize_term] in bodyLater |- *.
  all: unfold normalize_nonproof_term in bodyLater |- *.
  all: destruct (type_head Γ A nA _ hA) as [B [typeRed typeNormal]].
  all: destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ u)) as [bodyHead|]
    eqn:bodyHeadSuccess; [|discriminate].
  all: assert (bodyEndpoint : bodyHead.(head_term) = u)
    by (eapply run_normalization_head_endpoint;
      [apply dn_red_refl|exact normal|exact bodyHeadSuccess]).
  all: rw headLater.
  all: destruct head as [v reduction whnormal source], bodyHead as [w bodyRed bodyNormal bodySource];
    cbn in endpoint, bodyEndpoint, bodyLater |- *; subst v w.
  all: assert (sourceSuccess : normalize_term_head (sq wfΣ) guards
    (run_normalization (sq wfΣ) guards fuel) Γ u B nA _ typeNormal bodyNormal <> None)
    by (destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
      Γ u B nA _ typeNormal bodyNormal); [discriminate|discriminate]).
  all: pose proof (normalize_term_head_certificate_compatible (run_normalization (sq wfΣ) guards fuel)
    (run_normalization_term_certificate_compatible fuel) Γ u B nA _
    typeNormal typeNormal bodyNormal whnormal sourceSuccess) as target.
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ u B nA _ typeNormal whnormal) as [[result resultNormal]|]; [discriminate|contradiction].
Defined.

Lemma entry_fuel_before_head_reduction Γ t u A s :
  whred Σ Γ t u -> whnf Σ Γ u ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ u A s <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros red normal head entry.
  destruct (normalize_with_fuel_bound wfΣ guards Γ u A s entry)
    as [bodyFuel [nA [hA [nf [cert [typeSuccess bodySuccess]]]]]].
  destruct (term_fuel_before_head_reduction Γ t u A nA s hA red normal head
    (existT _ bodyFuel (existT _ (existT _ nf cert) bodySuccess)))
    as [termFuel [[result resultNormal] termSuccess]].
  exists (Nat.max bodyFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards bodyFuel termFuel Γ t A s nA hA
    result resultNormal typeSuccess termSuccess). discriminate.
Defined.

(** Successful term computation also transfers to its weak-head endpoint.
    The endpoint head bound accounts for any guard checks when replaying it. *)
Lemma term_fuel_after_head_reduction Γ t u A nA s
    (hA : deep_type Σ Γ A nA s) :
  whred Σ Γ t u -> whnf Σ Γ u ->
  query_fuel_bound wfΣ guards (task_head Γ u) ->
  query_fuel_bound wfΣ guards (task_term Γ t A nA s hA) ->
  query_fuel_bound wfΣ guards (task_term Γ u A nA s hA).
Proof.
  intros red normal [headFuel [head headSuccess]] [bodyFuel [[nf cert] bodySuccess]].
  pose (fuel := Nat.max headFuel bodyFuel).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel (Nat.le_max_l _ _)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards bodyFuel (Datatypes.S fuel)
    ltac:(unfold fuel; lia) _ _ bodySuccess) as bodyLater.
  assert (endpoint : head.(head_term) = u).
  { eapply run_normalization_head_endpoint; [apply dn_red_refl|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: cbn [run_normalization normalization_step normalize_term] in bodyLater |- *.
  all: unfold normalize_nonproof_term in bodyLater |- *.
  all: destruct (type_head Γ A nA _ hA) as [B [typeRed typeNormal]].
  all: destruct (run_normalization (sq wfΣ) guards fuel (task_head Γ t)) as [bodyHead|]
    eqn:bodyHeadSuccess; [|discriminate].
  all: assert (bodyEndpoint : bodyHead.(head_term) = u)
    by (eapply run_normalization_head_endpoint;
      [exact red|exact normal|exact bodyHeadSuccess]).
  all: rw headLater.
  all: destruct head as [v reduction whnormal source], bodyHead as [w bodyRed bodyNormal bodySource];
    cbn in endpoint, bodyEndpoint, bodyLater |- *; subst v w.
  all: assert (sourceSuccess : normalize_term_head (sq wfΣ) guards
    (run_normalization (sq wfΣ) guards fuel) Γ u B nA _ typeNormal bodyNormal <> None)
    by (destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
      Γ u B nA _ typeNormal bodyNormal); [discriminate|discriminate]).
  all: pose proof (normalize_term_head_certificate_compatible (run_normalization (sq wfΣ) guards fuel)
    (run_normalization_term_certificate_compatible fuel) Γ u B nA _
    typeNormal typeNormal bodyNormal whnormal sourceSuccess) as target.
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ u B nA _ typeNormal whnormal) as [[result resultNormal]|]; [discriminate|contradiction].
Defined.

Lemma entry_fuel_after_head_reduction Γ t u A s :
  whred Σ Γ t u -> whnf Σ Γ u ->
  query_fuel_bound wfΣ guards (task_head Γ u) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ u A s <> None}.
Proof.
  intros red normal head entry.
  destruct (normalize_with_fuel_bound wfΣ guards Γ t A s entry)
    as [bodyFuel [nA [hA [nf [cert [typeSuccess bodySuccess]]]]]].
  destruct (term_fuel_after_head_reduction Γ t u A nA s hA red normal head
    (existT _ bodyFuel (existT _ (existT _ nf cert) bodySuccess)))
    as [termFuel [[result resultNormal] termSuccess]].
  exists (Nat.max bodyFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards bodyFuel termFuel Γ u A s nA hA
    result resultNormal typeSuccess termSuccess). discriminate.
Defined.

(** Fuel for the reduction rule is assembled from the recursive endpoint
    entry point and the two source queries. *)
Lemma reduction_entry_fuel Γ t u A B s
    (typeRed : deep_red_type Σ Γ A B s)
    (termRed : deep_red_term Σ Γ t u B s) :
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ u B s <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros typeBound headBound endpointBound. depelim termRed.
  apply (entry_fuel_before_type_reduction Γ t A B s typeRed typeBound).
  exact (entry_fuel_before_head_reduction Γ t u B s termRed1 termRed2 headBound endpointBound).
Defined.

(** Types used as terms share the recursive checks of type normalization. *)
Lemma normalize_term_sort_from_type_head (worker : normalization_worker (Σ := Σ))
    Γ t S U (hType : deep_type_whnf Σ Γ (tSort S) (nfSort S) U) :
  isSort t || isProd t || isInd t = true ->
  normalize_type_head worker Γ t S <> None ->
  normalize_term_sort (sq wfΣ) worker Γ t S U hType <> None.
Proof.
  intros shape succeeds. destruct t; cbn [isSort isProd isInd] in shape; try discriminate.
  all: cbn [normalize_type_head normalize_term_sort] in succeeds |- *.
  all: repeat first [solve [exfalso; apply succeeds; reflexivity] |
    progress copy_certificate_checks worker succeeds |
    match goal with |- context [@Classes.eq_dec ?ty ?eqd ?x ?y] =>
      destruct (@Classes.eq_dec ty eqd x y) end |
    match goal with |- when_verified ?test ?next <> None =>
      apply verified_not_none; [assumption|intro] end].
Qed.

Lemma computational_sort_type_wf Γ S U
    (hType : deep_type_whnf Σ Γ (tSort S) (nfSort S) U) : wf_sort Σ S.
Proof.
  depelim hType; [exact w|].
  pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hType1) as impossible.
  discriminate impossible.
Qed.

Lemma normalize_term_head_sort_from_type_head (worker : normalization_worker (Σ := Σ))
    Γ t S U (hType : deep_type_whnf Σ Γ (tSort S) (nfSort S) U)
    (normal : whnf Σ Γ t) :
  isSort t || isProd t || isInd t = true ->
  normalize_type_head worker Γ t S <> None ->
  normalize_term_head (sq wfΣ) guards worker Γ t (tSort S) (nfSort S) U hType normal <> None.
Proof.
  intros shape succeeds. depelim hType.
  - assert (canonical : e' = eq_refl) by (apply UIP_dec; apply normal_form_syntax_eq_dec).
    subst e'. cbn in H. subst hType0.
    cbn [normalize_term_head normalize_term_head_certificate].
    eapply normalize_term_sort_from_type_head; [exact shape|exact succeeds].
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hType1) as impossible.
    discriminate impossible.
Qed.

Lemma sort_type_term_fuel Γ t u T S U
    (typeRed : deep_red_type Σ Γ T (tSort S) U)
    (hType : deep_type_whnf Σ Γ (tSort S) (nfSort S) U) :
  whred Σ Γ t u -> whnf Σ Γ u ->
  isSort u || isProd u || isInd u = true ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  type_head_fuel_bound wfΣ guards Γ u S ->
  query_fuel_bound wfΣ guards
    (task_term Γ t T (nfSort S) U (dn_type_red Σ Γ T (tSort S) (nfSort S) U typeRed hType)).
Proof.
  intros red normal shape [headFuel [head headSuccess]] [typeFuel typeSuccess].
  pose (fuel := Nat.max headFuel typeFuel).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel (Nat.le_max_l _ _)
    _ _ headSuccess) as headLater.
  pose proof (type_head_fuel_extends wfΣ guards Γ u S typeFuel fuel (Nat.le_max_r _ _) typeSuccess)
    as typeLater.
  assert (endpoint : head.(head_term) = u).
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct U as [| |level]; [discriminate| |].
  all: change (normalize_nonproof_term (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ t T (nfSort S) _ (dn_type_red Σ Γ T (tSort S) (nfSort S) _ typeRed hType) eq_refl <> None).
  all: unfold normalize_nonproof_term; cbn [type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction whnormal source]; cbn in endpoint |- *; subst v.
  all: assert (succeeds : normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ u (tSort S) (nfSort S) _ hType whnormal <> None).
  all: try solve [eapply normalize_term_head_sort_from_type_head; [exact shape|exact typeLater]].
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ u (tSort S) (nfSort S) _ hType whnormal) as [[nf cert]|]; [discriminate|contradiction].
Defined.

Lemma sort_type_entry_fuel Γ t u T S U
    (typeRed : deep_red_type Σ Γ T (tSort S) U) :
  whred Σ Γ t u -> whnf Σ Γ u ->
  isSort u || isProd u || isInd u = true ->
  query_fuel_bound wfΣ guards (task_type Γ T U) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  type_head_fuel_bound wfΣ guards Γ u S ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t T U <> None}.
Proof.
  intros red normal shape [typeFuel [[nT cache] typeSuccess]] head value.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'. depelim cache2.
  - destruct (sort_type_term_fuel Γ t u T S U cache1
      (dn_type_sort Σ Γ S U w w0 e) red normal shape head value)
      as [termFuel [[nf cert] termSuccess]].
    exists (Nat.max typeFuel termFuel).
    rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t T U _ _ nf cert
      typeSuccess termSuccess). discriminate.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ cache2_1) as impossible.
    discriminate impossible.
Defined.

Lemma computational_red_type_at_sort Γ A B s
    (red : deep_red_type Σ Γ A B s) requested :
  deep_red_type Σ Γ A B requested.
Proof. depelim red. exact (dn_red_type Σ Γ A B requested red1 red2). Defined.

Lemma computational_red_term_at_sort Γ t u A s
    (red : deep_red_term Σ Γ t u A s) requested :
  deep_red_term Σ Γ t u A requested.
Proof. depelim red. exact (dn_red_term Σ Γ t u A requested red1 red2). Defined.

(** A successful type query establishes validity of the requested sort.
    This allows the reference certificate to be used at that equal sort. *)
Lemma computational_type_whnf_from_query Γ A nA s
    (reference : deep_type_whnf Σ Γ A nA s) requested :
  normal_sort_eqb Σ s requested = true ->
  query_fuel_bound wfΣ guards (task_type Γ A requested) ->
  deep_type_whnf Σ Γ A nA requested.
Proof.
  intros equal [fuel [[form cert] success]].
  exact (computational_type_whnf_at_sort Γ A nA s reference requested
    (computed_type_sort_wf _ cert) equal).
Defined.

(** Function eta expansion uses the domain and codomain certificates already
    stored in the normalized type. The body call needs its own recursive bound;
    no typing or normalization assumption is required for this step. *)
Lemma function_term_fuel Γ t f T na sa sb A B S nA nB
    (sorted : wf_sort Σ S) (relevance : isSortRel sa na.(binder_relevance))
    (equal : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
    (domain : deep_type Σ Γ A nA sa)
    (codomain : deep_type Σ (Γ ,, vass na sa A) B nB sb)
    (typeRed : deep_red_type Σ Γ T (tProd na sa sb A B) S) :
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards
    (task_term (Γ ,, vass na sa A)
      (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      B nB sb codomain) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t T (nfProd na.(binder_relevance) sa sb nA nB) S
      (dn_type_red Σ Γ T (tProd na sa sb A B) _ S typeRed
        (dn_type_prod Σ Γ na sa sb A B S nA nB sorted relevance equal domain codomain))).
Proof.
  intros red normal [headFuel [head headSuccess]] [bodyFuel [body bodySuccess]].
  pose (fuel := (headFuel + bodyFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards bodyFuel fuel ltac:(unfold fuel; lia)
    _ _ bodySuccess) as bodyLater.
  assert (endpoint : head.(head_term) = f).
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct S as [| |u]; [discriminate| |].
  all: change (normalize_term (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ t T (nfProd na.(binder_relevance) sa sb nA nB) _
      (dn_type_red Σ Γ T (tProd na sa sb A B) _ _ typeRed
        (dn_type_prod Σ Γ na sa sb A B _ nA nB sorted relevance equal domain codomain)) <> None).
  all: cbn [normalize_term normalize_nonproof_term type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction computed cache]; cbn [head_term] in endpoint |- *;
    subst v.
  all: cbn [normalize_term_head normalize_term_head_certificate normalize_term_function].
  all: unfold normalize_term_function; rw bodyLater; destruct body; discriminate.
Defined.
Lemma normalize_term_cofix_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx decl args i u params md id nI s
    (declared : declared_inductive Σ i md id) (noteta : eta_record id = false)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true ->
  worker (task_mfix Γ (fix_context ds) ds) <> None ->
  worker (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) <> None ->
  worker (task_type Γ T s) <> None ->
  normalize_term_cofix guards worker Γ ds idx args i u params md id nI s declared noteta hI <> None.
Proof.
  intros selected guarded wellformed forms definitions spine result.
  unfold normalize_term_cofix.
  lazymatch goal with |- ?F ?witness <> None =>
    let abstracted := eval pattern (nth_error ds idx) at 1 in F in
    lazymatch abstracted with ?fn0 ?input0 =>
      eapply observed_not_none with (next := fn0) (observed := Some decl);
      [exact selected|intro evidenceSelected]
    end
  end.
  cbn beta iota zeta. destruct (guards CoFix Γ ds); [|contradiction].
  apply verified_not_none; [exact wellformed|intro wfWitness].
  destruct (worker (task_mfix Γ (fix_context ds) ds)) as [[nds hds]|]; [|contradiction].
  destruct (worker (task_spine Γ (tCoFix ds idx) decl.(dtype) args s))
    as [[margs [B hspine]]|]; [|contradiction].
  pose proof (computational_spine_result_type Γ (tCoFix ds idx) decl.(dtype)
    args nargs T reference margs B hspine) as endpoint. subst B.
  destruct (worker (task_type Γ T s)) as [[mT hT]|]; [|contradiction].
  apply verified_not_none; [|intro typeWitness; discriminate].
  eapply normal_form_eqb_trans; [exact forms|].
  exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ referenceType hT).1.
Qed.

Lemma normalize_term_head_cofix_success (worker : normalization_worker (Σ := Σ))
    Γ ds idx decl args i u params md id nI s
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    (normal : whnf Σ Γ (mkApps (tCoFix ds idx) args))
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  declared_inductive Σ i md id -> eta_record id = false ->
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true ->
  worker (task_mfix Γ (fix_context ds) ds) <> None ->
  worker (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) <> None ->
  worker (task_type Γ T s) <> None ->
  normalize_term_head (sq wfΣ) guards worker Γ (mkApps (tCoFix ds idx) args)
    (tInd i u params) nI s hI normal <> None.
Proof.
  intros declared noteta selected guarded wellformed forms definitions spine result.
  depelim hI.
  - destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [sameMd sameId].
    subst mdecl idecl.
    cbn [normalize_term_head normalize_term_head_certificate].
    unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record id) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := false);
        [exact noteta|intro evidenceEta]
      end
    end.
    cbn beta iota zeta.
    induction args using rev_ind.
    all: try destruct x.
    all: rw ?mkApps_app; cbn [mkApps mkApp].
    all: unfold normalize_term_ind_other.
    all: lazymatch type of reference with deep_spine _ _ _ _ ?arguments _ _ =>
      lazymatch goal with |- ?F ?witness <> None =>
        lazymatch F with context [decompose_app ?term] =>
          let abstracted := eval pattern (decompose_app term) at 1 in F in
          lazymatch abstracted with ?fn0 ?input0 =>
            eapply observed_not_none with (next := fn0) (observed := (tCoFix ds idx, arguments));
            [unfold decompose_app; cbn [decompose_app_rec];
              rw ?decompose_app_rec_mkApps; cbn [decompose_app_rec]; rw ?app_nil_r; reflexivity|intro evidence]
          end
        end
      end
    end.
    all: cbn beta iota zeta.
    all: apply (transport_option_not_none (fun t =>
      {n & deep_normal_whnf Σ Γ t n (tInd i u params) (nfInd i (normal_instance u) nargs) s})).
    all: eapply normalize_term_cofix_success; eassumption.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hI1) as impossible.
    discriminate impossible.
Qed.

Lemma cofix_term_fuel Γ t A ds idx decl args i u params md id nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  declared_inductive Σ i md id -> eta_record id = false ->
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true -> whred Σ Γ t (mkApps (tCoFix ds idx) args) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_mfix Γ (fix_context ds) ds) ->
  query_fuel_bound wfΣ guards (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) ->
  query_fuel_bound wfΣ guards (task_type Γ T s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nI s (dn_type_red Σ Γ A (tInd i u params) nI s typeRed hI)).
Proof.
  intros declared noteta selected guarded wellformed forms red
    [headFuel [head headSuccess]] [definitionsFuel [definitions definitionsSuccess]]
    [spineFuel [spine spineSuccess]] [resultFuel [result resultSuccess]].
  pose (fuel := (headFuel + definitionsFuel + spineFuel + resultFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards definitionsFuel fuel ltac:(unfold fuel; lia)
    _ _ definitionsSuccess) as definitionsLater.
  pose proof (run_normalization_extends wfΣ guards spineFuel fuel ltac:(unfold fuel; lia)
    _ _ spineSuccess) as spineLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  assert (endpoint : head.(head_term) = mkApps (tCoFix ds idx) args).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_cofix_app|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: change (normalize_nonproof_term (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ t A nI _ (dn_type_red Σ Γ A (tInd i u params) nI _ typeRed hI) eq_refl <> None).
  all: unfold normalize_nonproof_term; cbn [type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction normal cache]; cbn in endpoint |- *; subst v.
  all: pose proof (normalize_term_head_cofix_success (run_normalization (sq wfΣ) guards fuel)
    Γ ds idx decl args i u params md id nI _ hI normal nargs T nT sT reference referenceType
    declared noteta selected guarded wellformed forms
    ltac:(rw definitionsLater; discriminate) ltac:(rw spineLater; discriminate)
    ltac:(rw resultLater; discriminate)) as succeeds.
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ (mkApps (tCoFix ds idx) args) (tInd i u params) nI _ hI normal)
    as [[nf cert]|]; [discriminate|contradiction].
Defined.

Lemma normalize_term_head_record_success (worker : normalization_worker (Σ := Σ))
    Γ t i u params md id cd nI s
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    (normal : whnf Σ Γ t) :
  declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
  worker (task_args Γ (params ++ record_projections i md id u params t)
    (List.rev (cstr_telescope i md cd u))) <> None ->
  normalize_term_head (sq wfΣ) guards worker Γ t (tInd i u params) nI s hI normal <> None.
Proof.
  intros constructor eta arguments. depelim hI.
  - destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 constructor))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [sameMd sameId].
    subst mdecl idecl.
    assert (lookup : lookup_constructor Σ i 0 = Some (md, id, cd)).
    { apply (declared_constructor_lookup_gen (id := (i, 0))).
      exact (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) constructor). }
    cbn [normalize_term_head normalize_term_head_certificate]. unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record id) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := true);
        [exact eta|intro evidenceEta]
      end
    end.
    cbn beta iota zeta.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (lookup_constructor Σ i 0) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := Some (md, id, cd));
        [exact lookup|intro evidence]
      end
    end.
    cbn beta iota zeta.
    destruct (worker (task_args Γ (params ++ record_projections i md id u params t)
      (List.rev (cstr_telescope i md cd u)))) as [[recordArgs hargs]|]; [discriminate|contradiction].
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hI1) as impossible.
    discriminate impossible.
Qed.

Lemma record_term_fuel Γ t f A i u params md id cd nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s) :
  declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ (params ++ record_projections i md id u params f)
    (List.rev (cstr_telescope i md cd u))) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nI s (dn_type_red Σ Γ A (tInd i u params) nI s typeRed hI)).
Proof.
  intros constructor eta red normal [headFuel [head headSuccess]]
    [argumentsFuel [arguments argumentsSuccess]].
  pose (fuel := (headFuel + argumentsFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards argumentsFuel fuel ltac:(unfold fuel; lia)
    _ _ argumentsSuccess) as argumentsLater.
  assert (endpoint : head.(head_term) = f).
  { eapply run_normalization_head_endpoint; [exact red|exact normal|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: change (normalize_nonproof_term (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ t A nI _ (dn_type_red Σ Γ A (tInd i u params) nI _ typeRed hI) eq_refl <> None).
  all: unfold normalize_nonproof_term; cbn [type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [v reduction headNormal cache]; cbn in endpoint |- *; subst v.
  all: pose proof (normalize_term_head_record_success (run_normalization (sq wfΣ) guards fuel)
    Γ f i u params md id cd nI _ hI headNormal constructor eta
    ltac:(rw argumentsLater; discriminate)) as succeeds.
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ f (tInd i u params) nI _ hI headNormal) as [[nf cert]|]; [discriminate|contradiction].
Defined.

Lemma normalize_term_head_constructor_success (worker : normalization_worker (Σ := Σ))
    Γ i k u args md id cd v params nI s
    (hI : deep_type_whnf Σ Γ (tInd i v params) nI s)
    (normal : whnf Σ Γ (tConstruct i k u args)) nT sT
    (referenceType : deep_type Σ Γ (cstr_node_type i md cd u args) nT sT) :
  declared_constructor Σ (i, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false -> normal_form_eqb Σ nI nT = true ->
  worker (task_args Γ args (List.rev (cstr_telescope i md cd u))) <> None ->
  worker (task_type Γ (cstr_node_type i md cd u args) s) <> None ->
  normalize_term_head (sq wfΣ) guards worker Γ (tConstruct i k u args)
    (tInd i v params) nI s hI normal <> None.
Proof.
  intros constructor instance noteta forms arguments result. depelim hI.
  - destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 constructor))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)) as [sameMd sameId].
    subst mdecl idecl.
    assert (lookup : lookup_constructor Σ i k = Some (md, id, cd)).
    { apply (declared_constructor_lookup_gen (id := (i, k))).
      exact (declared_constructor_to_gen (P := lift_typing typing) (wfΣ := wfΣ) constructor). }
    cbn [normalize_term_head normalize_term_head_certificate]. unfold normalize_term_ind.
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (eta_record id) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := false);
        [exact noteta|intro evidenceEta]
      end
    end.
    cbn beta iota zeta. destruct (computable_eq_dec i i); [|contradiction].
    lazymatch goal with |- ?F ?witness <> None =>
      let abstracted := eval pattern (lookup_constructor Σ i k) at 1 in F in
      lazymatch abstracted with ?fn0 ?input0 =>
        eapply observed_not_none with (next := fn0) (observed := Some (md, id, cd));
        [exact lookup|intro evidence]
      end
    end.
    cbn beta iota zeta. destruct (instance_dec (Σ := Σ) md.(ind_universes) u); [|contradiction].
    apply verified_not_none; [rw noteta; reflexivity|intro etaWitness].
    destruct (worker (task_args Γ args (List.rev (cstr_telescope i md cd u))))
      as [[constructorArgs hargs]|]; [|contradiction].
    destruct (worker (task_type Γ (cstr_node_type i md cd u args) s))
      as [[mT hT]|]; [|contradiction].
    apply verified_not_none; [|intro typeWitness; discriminate].
    eapply normal_form_eqb_trans; [exact forms|].
    exact (PCUICDeepNormalDeterminism.deep_type_unique wfΣ referenceType hT).1.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ hI1) as impossible.
    discriminate impossible.
Qed.

Lemma constructor_term_fuel Γ t A i k u args md id cd v params nI s
    (typeRed : deep_red_type Σ Γ A (tInd i v params) s)
    (hI : deep_type_whnf Σ Γ (tInd i v params) nI s) nT sT
    (referenceType : deep_type Σ Γ (cstr_node_type i md cd u args) nT sT) :
  declared_constructor Σ (i, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false -> normal_form_eqb Σ nI nT = true ->
  whred Σ Γ t (tConstruct i k u args) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ args (List.rev (cstr_telescope i md cd u))) ->
  query_fuel_bound wfΣ guards (task_type Γ (cstr_node_type i md cd u args) s) ->
  query_fuel_bound wfΣ guards
    (task_term Γ t A nI s (dn_type_red Σ Γ A (tInd i v params) nI s typeRed hI)).
Proof.
  intros constructor instance noteta forms red [headFuel [head headSuccess]]
    [argumentsFuel [arguments argumentsSuccess]] [resultFuel [result resultSuccess]].
  pose (fuel := (headFuel + argumentsFuel + resultFuel)%nat).
  pose proof (run_normalization_extends wfΣ guards headFuel fuel ltac:(unfold fuel; lia)
    _ _ headSuccess) as headLater.
  pose proof (run_normalization_extends wfΣ guards argumentsFuel fuel ltac:(unfold fuel; lia)
    _ _ argumentsSuccess) as argumentsLater.
  pose proof (run_normalization_extends wfΣ guards resultFuel fuel ltac:(unfold fuel; lia)
    _ _ resultSuccess) as resultLater.
  assert (endpoint : head.(head_term) = tConstruct i k u args).
  { eapply run_normalization_head_endpoint;
      [exact red|apply dn_whnf_construct|exact headLater]. }
  apply (query_fuel_bound_of_success wfΣ guards _ (Datatypes.S fuel)).
  destruct s as [| |level]; [discriminate| |].
  all: change (normalize_nonproof_term (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ t A nI _ (dn_type_red Σ Γ A (tInd i v params) nI _ typeRed hI) eq_refl <> None).
  all: unfold normalize_nonproof_term; cbn [type_head normalized_type_head_certificate].
  all: rw headLater.
  all: destruct head as [node reduction normal cache]; cbn in endpoint |- *; subst node.
  all: pose proof (normalize_term_head_constructor_success (run_normalization (sq wfΣ) guards fuel)
    Γ i k u args md id cd v params nI _ hI normal nT sT referenceType
    constructor instance noteta forms ltac:(rw argumentsLater; discriminate)
    ltac:(rw resultLater; discriminate)) as succeeds.
  all: destruct (normalize_term_head (sq wfΣ) guards (run_normalization (sq wfΣ) guards fuel)
    Γ (tConstruct i k u args) (tInd i v params) nI _ hI normal)
    as [[nf cert]|]; [discriminate|contradiction].
Defined.

(** The entry point must use the certificate returned by its type query.
    Comparing that certificate with the reference type transfers the cache
    checks without requiring equality of certificate objects. *)
Lemma constructor_entry_fuel Γ t A i k u args md id cd v params nI s
    (typeRed : deep_red_type Σ Γ A (tInd i v params) s)
    (hI : deep_type_whnf Σ Γ (tInd i v params) nI s) nT sT
    (referenceType : deep_type Σ Γ (cstr_node_type i md cd u args) nT sT) :
  declared_constructor Σ (i, k) md id cd -> consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false -> normal_form_eqb Σ nI nT = true ->
  whred Σ Γ t (tConstruct i k u args) ->
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ args (List.rev (cstr_telescope i md cd u))) ->
  query_fuel_bound wfΣ guards (task_type Γ (cstr_node_type i md cd u args) s) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros constructor instance noteta forms red [typeFuel [[mI cache] typeSuccess]]
    head arguments result.
  pose proof (PCUICDeepNormalDeterminism.deep_type_unique wfΣ
    (dn_type_red Σ Γ A (tInd i v params) nI s typeRed hI) cache).1 as cacheForms.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'.
  assert (computedForms : normal_form_eqb Σ mI nT = true).
  { eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact cacheForms|exact forms]. }
  destruct (constructor_term_fuel Γ t A i k u args md id cd v params mI s cache1 cache2
    nT sT referenceType constructor instance noteta computedForms red head arguments result)
    as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s mI
    (dn_type_red Σ Γ A (tInd i v params) mI s cache1 cache2) nf cert typeSuccess termSuccess).
  discriminate.
Defined.

Lemma record_entry_fuel Γ t f A i u params md id cd nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s) :
  declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_args Γ (params ++ record_projections i md id u params f)
    (List.rev (cstr_telescope i md cd u))) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros constructor eta red normal [typeFuel [[mI cache] typeSuccess]] head arguments.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'.
  destruct (record_term_fuel Γ t f A i u params md id cd mI s cache1 cache2
    constructor eta red normal head arguments) as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s mI
    (dn_type_red Σ Γ A (tInd i u params) mI s cache1 cache2) nf cert typeSuccess termSuccess).
  discriminate.
Defined.

Lemma cofix_entry_fuel Γ t A ds idx decl args i u params md id nI s
    (typeRed : deep_red_type Σ Γ A (tInd i u params) s)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    nargs T nT sT (reference : deep_spine Σ Γ (tCoFix ds idx) decl.(dtype) args nargs T)
    (referenceType : deep_type Σ Γ T nT sT) :
  declared_inductive Σ i md id -> eta_record id = false ->
  nth_error ds idx = Some decl -> cofix_guard Σ Γ ds -> wf_cofixpoint Σ ds ->
  normal_form_eqb Σ nI nT = true -> whred Σ Γ t (mkApps (tCoFix ds idx) args) ->
  query_fuel_bound wfΣ guards (task_type Γ A s) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  query_fuel_bound wfΣ guards (task_mfix Γ (fix_context ds) ds) ->
  query_fuel_bound wfΣ guards (task_spine Γ (tCoFix ds idx) decl.(dtype) args s) ->
  query_fuel_bound wfΣ guards (task_type Γ T s) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A s <> None}.
Proof.
  intros declared noteta selected guarded wellformed forms red
    [typeFuel [[mI cache] typeSuccess]] head definitions spine result.
  pose proof (PCUICDeepNormalDeterminism.deep_type_unique wfΣ
    (dn_type_red Σ Γ A (tInd i u params) nI s typeRed hI) cache).1 as cacheForms.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'.
  assert (computedForms : normal_form_eqb Σ mI nT = true).
  { eapply normal_form_eqb_trans; [apply normal_form_eqb_sym; exact cacheForms|exact forms]. }
  destruct (cofix_term_fuel Γ t A ds idx decl args i u params md id mI s cache1 cache2
    nargs T nT sT reference referenceType declared noteta selected guarded wellformed
    computedForms red head definitions spine result) as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max typeFuel termFuel).
  rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t A s mI
    (dn_type_red Σ Γ A (tInd i u params) mI s cache1 cache2) nf cert typeSuccess termSuccess).
  discriminate.
Defined.

Lemma function_entry_fuel Γ t f T na sa sb A B S
    (typeRed : deep_red_type Σ Γ T (tProd na sa sb A B) S) :
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_type Γ T S) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  (forall mB (hB : deep_type Σ (Γ ,, vass na sa A) B mB sb),
    query_fuel_bound wfΣ guards
      (task_term (Γ ,, vass na sa A)
        (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B mB sb hB)) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t T S <> None}.
Proof.
  intros red normal [typeFuel [[mT cache] typeSuccess]] head body.
  depelim cache.
  pose proof (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
    _ _ cache1) as endpoint. subst A'. depelim cache2.
  - destruct (function_term_fuel Γ t f T na sa sb A B S nA nB w e e0
      cache2_1 cache2_2 cache1 red normal head (body _ cache2_2))
      as [termFuel [[nf cert] termSuccess]].
    exists (Nat.max typeFuel termFuel).
    rw (normalize_with_fuel_combine wfΣ guards typeFuel termFuel Γ t T S _ _ nf cert
      typeSuccess termSuccess). discriminate.
  - pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ cache2_1) as impossible.
    discriminate impossible.
Defined.

(** Function eta uses the codomain certificate produced while its type is
    evaluated. A successful recursive body entry point supplies the matching
    term query through the cache provenance lemma. *)
Lemma function_entry_fuel_from_body Γ t f T na sa sb A B S
    (typeRed : deep_red_type Σ Γ T (tProd na sa sb A B) S) :
  whred Σ Γ t f -> whnf Σ Γ f ->
  query_fuel_bound wfΣ guards (task_type Γ T S) ->
  query_fuel_bound wfΣ guards (task_head Γ t) ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel (Γ ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B sb <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t T S <> None}.
Proof.
  intros red normal [typeFuel [result typeSuccess]] head body.
  pose proof typeSuccess as typeQuery.
  destruct typeFuel as [|typeFuel]; [discriminate|].
  change (normalize_type (run_normalization (sq wfΣ) guards typeFuel) Γ T S = Some result)
    in typeSuccess.
  unfold normalize_type in typeSuccess.
  destruct (run_normalization (sq wfΣ) guards typeFuel (task_head Γ T))
    as [[P reduction typeNormal source]|] eqn:headType; [|discriminate].
  assert (endpoint : P = tProd na sa sb A B).
  { symmetry. exact (PCUICDeepNormalDeterminism.normal_derivation_determinism wfΣ _ typeRed
      _ _ (dn_red_type Σ Γ T P S reduction typeNormal)). }
  subst P. cbn [head_term normalize_type_head] in typeSuccess.
  destruct (decide_reflected (PCUICWfUniverses.wf_sort_reflect Σ (s := S)))
    as [sorted|bad]; [|discriminate].
  destruct (Classes.eq_dec (relevance_of_sort sa) na.(binder_relevance))
    as [relevance|bad]; [|discriminate].
  lazymatch type of typeSuccess with context[when_verified ?test ?next] =>
    destruct (when_verified test next) as [partial|] eqn:verified; [|discriminate];
    eapply (verified_success_implies test next partial _);
      [intros equal continued|exact verified]
  end.
  destruct (run_normalization (sq wfΣ) guards typeFuel (task_type Γ A sa))
    as [[nA hA]|] eqn:domain; [|discriminate].
  destruct (run_normalization (sq wfΣ) guards typeFuel (task_type (Γ ,, vass na sa A) B sb))
    as [[nB hB]|] eqn:codomain; [|discriminate].
  assert (partialResult : partial = existT _ (nfProd na.(binder_relevance) sa sb nA nB)
    (dn_type_prod Σ Γ na sa sb A B S nA nB sorted relevance equal hA hB)) by congruence.
  subst partial. cbn [head_reduction head_normal] in typeSuccess.
  assert (returned : result = existT _ (nfProd na.(binder_relevance) sa sb nA nB)
    (dn_type_red Σ Γ T (tProd na sa sb A B) _ S
      (dn_red_type Σ Γ T (tProd na sa sb A B) S reduction typeNormal)
      (dn_type_prod Σ Γ na sa sb A B S nA nB sorted relevance equal hA hB))) by congruence.
  subst result.
  pose proof (term_fuel_from_entry_and_type_cache _ _ _ _ _ hB typeFuel codomain body)
    as bodyQuery.
  destruct (function_term_fuel Γ t f T na sa sb A B S nA nB sorted relevance equal hA hB
    (dn_red_type Σ Γ T (tProd na sa sb A B) S reduction typeNormal) red normal head bodyQuery)
    as [termFuel [[nf cert] termSuccess]].
  exists (Nat.max (Datatypes.S typeFuel) termFuel).
  rw (normalize_with_fuel_combine wfΣ guards (Datatypes.S typeFuel) termFuel
    Γ t T S _ _ nf cert typeQuery termSuccess). discriminate.
Defined.

End TermFuel.
