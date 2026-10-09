(* Distributed under the terms of the MIT license. *)
(** * Properties of computational normalization

    Successful evaluations retain their forms and certificates with more
    fuel, and agree with typing-certified normalization. Definition-only
    argument telescopes terminate without evaluating unused bodies. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormalDeterminism
  PCUICNormalComplete PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion PCUICNormalization TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section WorkerPreservation.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition worker_extends (w w' : normalization_worker (Σ := Σ)) : Prop :=
  forall q result, w q = Some result -> w' q = Some result.

Lemma verified_extends {A : Type} test (next next' : test = true -> option A) result :
 (forall p, next p = Some result -> next' p = Some result) ->
 when_verified test next = Some result -> when_verified test next' = Some result.
Proof. intros ext. unfold when_verified. destruct test; cbn; [apply ext|discriminate]. Qed.
Lemma transport_extends {I : Type} (F : I -> Type) {i j} (e : j = i)
    (left right : option (F i)) (result : F j) :
  (forall x, left = Some x -> right = Some x) ->
  eq_rect_r (fun k => option (F k)) left e = Some result ->
  eq_rect_r (fun k => option (F k)) right e = Some result.
Proof. destruct e. cbn. intros ext. apply ext. Qed.

Lemma option_map_extends {A B : Type} (mapper : A -> B)
    (left right : option A) (result : B) :
  (forall x, left = Some x -> right = Some x) ->
  option_map mapper left = Some result -> option_map mapper right = Some result.
Proof.
  intros ext. destruct left as [x|]; [rw (ext x eq_refl); trivial|discriminate].
Qed.

Lemma inspect_dependent_extends {I : Type} (P A : I -> Type) (input : I)
    (next next' : forall x, P x -> option (A x)) (witness : P input) (result : A input) :
  (forall x p r, next x p = Some r -> next' x p = Some r) ->
  next input witness = Some result -> next' input witness = Some result.
Proof. intros ext. exact (ext input witness result). Qed.

Local Ltac inspect_success_at input H :=
  lazymatch type of H with ?F ?witness = Some ?result =>
    let abstracted := eval pattern input at 1 in F in
    lazymatch abstracted with ?fn ?arg =>
      lazymatch goal with |- ?F' witness = Some result =>
        let abstracted' := eval pattern input at 1 in F' in
        lazymatch abstracted' with ?fn' ?arg' =>
          eapply inspect_dependent_extends with (next := fn) (next' := fn');
          [let observed := fresh "observed" in let E := fresh "observation" in
            let Hnew := fresh "success" in intros observed E ? Hnew;
            clear H; rename Hnew into H; destruct observed | exact H]
        end
      end
    end
  end.
Lemma inspect_dependent2_extends {I : Type} (P Q A : I -> Type) (input : I)
    (next next' : forall x, P x -> Q x -> option (A x))
    (p : P input) (q : Q input) (result : A input) :
  (forall x p q r, next x p q = Some r -> next' x p q = Some r) ->
  next input p q = Some result -> next' input p q = Some result.
Proof. intros ext. exact (ext input p q result). Qed.

Local Ltac inspect_success2_at input H :=
  lazymatch type of H with ?F ?p ?q = Some ?result =>
    let abstracted := eval pattern input at 1 in F in
    lazymatch abstracted with ?fn ?arg =>
      lazymatch goal with |- ?F' p q = Some result =>
        let abstracted' := eval pattern input at 1 in F' in
        lazymatch abstracted' with ?fn' ?arg' =>
          eapply inspect_dependent2_extends with (next := fn) (next' := fn');
          [let observed := fresh "observed" in let Hnew := fresh "success" in
            intros observed ? ? ? Hnew; clear H; rename Hnew into H;
            destruct observed | exact H]
        end
      end
    end
  end.
Local Ltac inspect_success H :=
  match type of H with
  | _ (@eq_refl ?I ?input) = Some _ => inspect_success_at input H
  | ?F ?witness = Some _ =>
      lazymatch type of witness with
      | whnf _ _ ?t => inspect_success_at t H
      end
  | ?F ?p ?q = Some _ =>
      lazymatch type of q with
      | deep_type_whnf _ _ ?t _ _ => inspect_success2_at t H
      end
  | context [PCUICAstUtils.decompose_app ?t] =>
      first [inspect_success_at (PCUICAstUtils.decompose_app t) H |
        inspect_success2_at (PCUICAstUtils.decompose_app t) H]
  end.
Local Ltac preserve_success w w' ext H :=
  repeat first [solve [exact H] | solve [discriminate H] |
    progress cbn [normalization_output] in * |
    match goal with E : w ?q = Some ?v |- _ => progress rw (ext q v E) end |
    match type of H with
    | option_map ?mapping ?lhs = Some ?v =>
      eapply option_map_extends with (mapper := mapping) (left := lhs);
      [let Hnew := fresh "success" in intros ? Hnew; clear H; rename Hnew into H | exact H]
    end |
    match type of H with
    | eq_rect_r ?family ?lhs ?e = Some ?v =>
      let transport_index := fresh "transport_index" in
      lazymatch type of e with @eq ?I ?target ?source =>
        pose (transport_index := source)
      end;
      let transported_type := eval cbv beta in (family transport_index) in
      lazymatch transported_type with option ?value_type =>
        let abstracted := eval pattern transport_index in value_type in
        lazymatch abstracted with ?value_family ?arg =>
          clear transport_index;
          eapply transport_extends with (F := value_family) (left := lhs)
        end
      end;
      [let Hnew := fresh "success" in intros ? Hnew; clear H; rename Hnew into H | exact H]
    end |
    match type of H with
    | when_verified ?b ?f = Some ?v =>
      eapply verified_extends with (next := f);
      [let p := fresh "verified" in let Hnew := fresh "success" in
        intros p Hnew; clear H; rename Hnew into H | exact H]
    end |
    multimatch type of H with
    | context [w ?q] =>
      let E := fresh "query" in destruct (w q) as [v|] eqn:E;
      [rw (ext _ _ E) |]
    end |
    match goal with
    | v : computed_head _ _ |- _ => destruct v
    | v : computed_neutral _ _ |- _ => destruct v
    end |
    inspect_success H |
    match type of H with
    | context [normal_form_eqb ?sig ?n ?m] => destruct (normal_form_eqb sig n m) eqn:?
    | context [normal_sort_eqb ?sig ?n ?m] => destruct (normal_sort_eqb sig n m) eqn:?
    | context [if ?x then _ else _] => destruct x eqn:?
    | context [let (_, _) := ?x in _] => destruct x eqn:?
    | context [match ?x with _ => _ end] => destruct x eqn:?
    end];
  try exact H; try discriminate H.
Lemma normalize_arguments_extends w w' (ext : worker_extends w w') Γ args Δ result :
 normalize_arguments w Γ args Δ = Some result ->
 normalize_arguments w' Γ args Δ = Some result.
Proof.
 intros H. unfold normalize_arguments in *.
 preserve_success w w' ext H.
Qed.
Lemma normalize_context_extends w w' (ext : worker_extends w w') Γ Δ result :
 normalize_context w Γ Δ = Some result -> normalize_context w' Γ Δ = Some result.
Proof. intros H. unfold normalize_context in *. preserve_success w w' ext H. Qed.
Lemma normalize_mfix_extends w w' (ext : worker_extends w w') Γ Ξ ds result :
 normalize_mfix w Γ Ξ ds = Some result -> normalize_mfix w' Γ Ξ ds = Some result.
Proof. intros H. unfold normalize_mfix in *. preserve_success w w' ext H. Qed.
Lemma normalize_spine_extends w w' (ext : worker_extends w w') Γ h T args hint result :
 normalize_spine w Γ h T args hint = Some result ->
 normalize_spine w' Γ h T args hint = Some result.
Proof. intros H. unfold normalize_spine in *. preserve_success w w' ext H. Qed.
Lemma normalize_branches_extends w w' (ext : worker_extends w w') Γ ci md id p k ctors brs result :
 normalize_branches w Γ ci md id p k ctors brs = Some result ->
 normalize_branches w' Γ ci md id p k ctors brs = Some result.
Proof. intros H. unfold normalize_branches in *. preserve_success w w' ext H. Qed.
Lemma original_neutral_extends w w' (ext : worker_extends w w') Γ t result :
  original_neutral w Γ t = Some result -> original_neutral w' Γ t = Some result.
Proof. intros H. unfold original_neutral in *. preserve_success w w' ext H. Qed.

Lemma finish_neutral_extends w w' (ext : worker_extends w w') Γ t n A s
    (h : deep_neutral Σ Γ t n A s) result :
  finish_neutral w Γ t n A s h = Some result ->
  finish_neutral w' Γ t n A s h = Some result.
Proof. intros H. unfold finish_neutral in *. preserve_success w w' ext H. Qed.

Context (wfΣ : wf Σ).

Lemma normalize_term_neutral_extends w w' (ext : worker_extends w w') Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) result :
  normalize_term_neutral (sq wfΣ) w Γ t A nA s hA = Some result ->
  normalize_term_neutral (sq wfΣ) w' Γ t A nA s hA = Some result.
Proof. intros H. unfold normalize_term_neutral in *. preserve_success w w' ext H. Qed.
Lemma normalize_type_neutral_extends w w' (ext : worker_extends w w') Γ A s result :
  normalize_type_neutral w Γ A s = Some result ->
  normalize_type_neutral w' Γ A s = Some result.
Proof. intros H. unfold normalize_type_neutral in *. preserve_success w w' ext H. Qed.

Lemma normalize_type_head_extends w w' (ext : worker_extends w w') Γ A s result :
  normalize_type_head w Γ A s = Some result ->
  normalize_type_head w' Γ A s = Some result.
Proof.
  destruct A; cbn [normalize_type_head];
    try (apply normalize_type_neutral_extends; exact ext).
  all: intros H; unfold normalize_type_head in *; preserve_success w w' ext H.
Qed.

Lemma normalize_type_extends w w' (ext : worker_extends w w') Γ A s result :
  normalize_type w Γ A s = Some result -> normalize_type w' Γ A s = Some result.
Proof.
  unfold normalize_type.
  destruct (w (task_head Γ A)) as [head|] eqn:head_result; [|discriminate].
  rw (ext _ _ head_result).
  destruct (normalize_type_head w Γ (head_term head) s) as [[nA hA]|] eqn:type_result;
    [|discriminate].
  rw (normalize_type_head_extends w w' ext _ _ _ _ type_result).
  trivial.
Qed.
Lemma normalize_term_sort_extends w w' (ext : worker_extends w w') Γ t S U
    (hType : deep_type_whnf Σ Γ (tSort S) (nfSort S) U) result :
  normalize_term_sort (sq wfΣ) w Γ t S U hType = Some result ->
  normalize_term_sort (sq wfΣ) w' Γ t S U hType = Some result.
Proof.
  destruct t; cbn [normalize_term_sort];
    try (apply normalize_term_neutral_extends; exact ext).
  all: intros H; unfold normalize_term_sort in *; preserve_success w w' ext H.
Qed.
Lemma normalize_term_function_extends w w' (ext : worker_extends w w')
    Γ f na sa sb A B S nA nB normal sorted rel sorts hA hB result :
  normalize_term_function w Γ f na sa sb A B S nA nB normal sorted rel sorts hA hB = Some result ->
  normalize_term_function w' Γ f na sa sb A B S nA nB normal sorted rel sorts hA hB = Some result.
Proof. intros H. unfold normalize_term_function in *. preserve_success w w' ext H. Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma normalize_term_cofix_extends w w' (ext : worker_extends w w')
    Γ ds idx args i u params md id nI s declared noteta hI result :
  normalize_term_cofix guards w Γ ds idx args i u params md id nI s declared noteta hI = Some result ->
  normalize_term_cofix guards w' Γ ds idx args i u params md id nI s declared noteta hI = Some result.
Proof. intros H. unfold normalize_term_cofix in *. preserve_success w w' ext H. Qed.

Lemma normalize_term_ind_other_extends w w' (ext : worker_extends w w')
    Γ t i u params md id nI s declared noteta hI result :
  normalize_term_ind_other (sq wfΣ) guards w Γ t i u params md id nI s declared noteta hI = Some result ->
  normalize_term_ind_other (sq wfΣ) guards w' Γ t i u params md id nI s declared noteta hI = Some result.
Proof.
  intros H. unfold normalize_term_ind_other, normalize_term_cofix,
    normalize_term_neutral in *. preserve_success w w' ext H.
Qed.

Lemma normalize_term_ind_extends w w' (ext : worker_extends w w')
    Γ t i u params md id nI s declared hI normal result :
  normalize_term_ind (sq wfΣ) guards w Γ t i u params md id nI s declared hI normal = Some result ->
  normalize_term_ind (sq wfΣ) guards w' Γ t i u params md id nI s declared hI normal = Some result.
Proof.
  intros H. unfold normalize_term_ind, normalize_term_ind_other,
    normalize_term_cofix, normalize_term_neutral in *. preserve_success w w' ext H.
Qed.
Definition term_head_extends_statement j :
    term_head_statement (Σ := Σ) j -> term_head_statement (Σ := Σ) j -> Prop :=
  match j as j0 return
    term_head_statement (Σ := Σ) j0 -> term_head_statement (Σ := Σ) j0 -> Prop with
  | nj_type_whnf Γ A nA s => fun left right =>
      forall t normal result, left t normal = Some result -> right t normal = Some result
  | _ => fun _ _ => True
  end.

Lemma normalize_term_head_certificate_extends w w' (ext : worker_extends w w')
    j (h : normal_derivation Σ j) :
  term_head_extends_statement j
    (normalize_term_head_certificate (sq wfΣ) guards w j h)
    (normalize_term_head_certificate (sq wfΣ) guards w' j h).
Proof.
  destruct h; cbn [term_head_extends_statement term_head_statement
    normalize_term_head_certificate]; try exact I.
  all: eauto using normalize_term_sort_extends, normalize_term_function_extends,
    normalize_term_ind_extends, normalize_term_neutral_extends.
Qed.

Lemma normalize_term_head_extends w w' (ext : worker_extends w w')
    Γ t A nA s hA normal result :
  normalize_term_head (sq wfΣ) guards w Γ t A nA s hA normal = Some result ->
  normalize_term_head (sq wfΣ) guards w' Γ t A nA s hA normal = Some result.
Proof.
  exact (normalize_term_head_certificate_extends w w' ext _ hA t normal result).
Qed.
Lemma normalize_nonproof_term_extends w w' (ext : worker_extends w w')
    Γ t A nA s hA nonproof result :
  normalize_nonproof_term (sq wfΣ) guards w Γ t A nA s hA nonproof = Some result ->
  normalize_nonproof_term (sq wfΣ) guards w' Γ t A nA s hA nonproof = Some result.
Proof.
  unfold normalize_nonproof_term.
  destruct (type_head Γ A nA s hA) as [A' [red normal]].
  destruct (w (task_head Γ t)) as [head|] eqn:head_result; [|discriminate].
  rw (ext _ _ head_result).
  destruct (normalize_term_head (sq wfΣ) guards w Γ (head_term head) A' nA s normal
    (head_normal head)) as [[n hn]|] eqn:term_result; [|discriminate].
  rw (normalize_term_head_extends w w' ext _ _ _ _ _ _ _ _ term_result).
  trivial.
Qed.

Lemma normalize_term_extends w w' (ext : worker_extends w w') Γ t A nA s hA result :
  normalize_term (sq wfΣ) guards w Γ t A nA s hA = Some result ->
  normalize_term (sq wfΣ) guards w' Γ t A nA s hA = Some result.
Proof.
  destruct s; cbn [normalize_term]; [trivial| |].
  all: apply normalize_nonproof_term_extends; exact ext.
Qed.
Lemma normalize_recursive_head_extends w w' (ext : worker_extends w w') Γ t result :
  normalize_recursive_head w Γ t = Some result ->
  normalize_recursive_head w' Γ t = Some result.
Proof.
  intros H. unfold normalize_recursive_head, normalize_fix_head, normalize_fix_result, continue_step in *.
  preserve_success w w' ext H.
Qed.

Lemma normalize_application_endpoint_extends w w' (ext : worker_extends w w')
    Γ na sa sb A B f a normal result :
  normalize_application_endpoint w Γ na sa sb A B f a normal = Some result ->
  normalize_application_endpoint w' Γ na sa sb A B f a normal = Some result.
Proof.
  intros H. unfold normalize_application_endpoint, normalize_recursive_head,
    normalize_fix_head, normalize_fix_result, continue_step in *.
  preserve_success w w' ext H.
Qed.

Lemma normalize_projection_endpoint_extends w w' (ext : worker_extends w w')
    Γ p u params s c normal result :
  normalize_projection_endpoint w Γ p u params s c normal = Some result ->
  normalize_projection_endpoint w' Γ p u params s c normal = Some result.
Proof.
  intros H. unfold normalize_projection_endpoint, normalize_projection_other, continue_step in *.
  preserve_success w w' ext H.
Qed.

Lemma normalize_case_endpoint_extends w w' (ext : worker_extends w w')
    Γ ci p c brs md id declared relevance normal result :
  normalize_case_endpoint w Γ ci p c brs md id declared relevance normal = Some result ->
  normalize_case_endpoint w' Γ ci p c brs md id declared relevance normal = Some result.
Proof.
  intros H. unfold normalize_case_endpoint, normalize_case_other, continue_step in *.
  preserve_success w w' ext H.
Qed.

Lemma normalize_head_extends w w' (ext : worker_extends w w') Γ t result :
  normalize_head w Γ t = Some result -> normalize_head w' Γ t = Some result.
Proof.
  intros H. unfold normalize_head, normalize_application_head, normalize_application_endpoint, normalize_recursive_head,
    normalize_fix_head, normalize_fix_result, normalize_projection_head, normalize_projection_endpoint, normalize_projection_other,
    normalize_case_head, normalize_case_endpoint, normalize_case_other, normalize_irrelevant_case_head, continue_step in *.
  preserve_success w w' ext H.
Qed.

Lemma normalize_case_components_extends w w' (ext : worker_extends w w')
    Γ ci md id p brs result :
  normalize_case_components w Γ ci md id p brs = Some result ->
  normalize_case_components w' Γ ci md id p brs = Some result.
Proof. intros H. unfold normalize_case_components in *. preserve_success w w' ext H. Qed.

Lemma normalize_neutral_extends w w' (ext : worker_extends w w') Γ t hint result :
  normalize_neutral guards w Γ t hint = Some result ->
  normalize_neutral guards w' Γ t hint = Some result.
Proof.
  intros H. unfold normalize_neutral, normalize_fix_neutral, normalize_application_neutral,
    normalize_projection_neutral, normalize_case_neutral, normalize_irrelevant_case_neutral,
    original_neutral, finish_neutral in *.
  preserve_success w w' ext H.
  all: repeat match goal with
    | e : worker_extends ?worker ?worker',
      E : normalize_case_components ?worker ?g ?ci ?md ?id ?p ?brs = Some ?v |- _ =>
      progress rw (normalize_case_components_extends worker worker' e _ _ _ _ _ _ _ E)
    | e : worker_extends ?worker ?worker',
      E : normalize_type_head ?worker ?g ?a ?s = Some ?v |- _ =>
      progress rw (normalize_type_head_extends worker worker' e _ _ _ _ E)
    end.
  all: preserve_success w w' ext H.
Qed.

Lemma normalization_step_extends w w' :
  worker_extends w w' -> worker_extends (normalization_step (sq wfΣ) guards w)
    (normalization_step (sq wfΣ) guards w').
Proof.
  intros ext q result. destruct q; cbn [normalization_step].
  - apply normalize_head_extends; exact ext.
  - apply normalize_type_extends; exact ext.
  - apply normalize_term_extends; exact ext.
  - apply normalize_neutral_extends; exact ext.
  - apply normalize_arguments_extends; exact ext.
  - apply normalize_spine_extends; exact ext.
  - apply normalize_context_extends; exact ext.
  - apply normalize_mfix_extends; exact ext.
  - apply normalize_branches_extends; exact ext.
Qed.
End WorkerPreservation.

Section ProofNormalization.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** At SProp, computing the type form suffices: the input proof is erased. *)
Lemma normalize_proof_with_fuel fuel Γ t A nA
    (hA : deep_type Σ Γ A nA sSProp) :
  run_normalization (sq wfΣ) guards fuel (task_type Γ A sSProp) = Some (existT _ nA hA) ->
  normalize_with_fuel (sq wfΣ) guards fuel Γ t A sSProp =
    Some {| normalized_term := nfProof nA; normalized_type := nA;
      normalization_derivation := dn_normal_proof Σ Γ t A nA hA |}.
Proof.
  intros type_result. destruct fuel as [|fuel]; [discriminate type_result|].
  unfold normalize_with_fuel. rw type_result. reflexivity.
Qed.

Lemma normalization_termination_proof Γ t A :
  {fuel : nat & run_normalization (sq wfΣ) guards fuel (task_type Γ A sSProp) <> None} ->
  {fuel : nat & normalize_with_fuel (sq wfΣ) guards fuel Γ t A sSProp <> None}.
Proof.
  intros [fuel terminates].
  destruct (run_normalization (sq wfΣ) guards fuel (task_type Γ A sSProp))
    as [[nA hA]|] eqn:type_result; [|exfalso; exact (terminates eq_refl)].
  exists fuel. rw (normalize_proof_with_fuel fuel Γ t A nA hA type_result).
  discriminate.
Qed.
End ProofNormalization.

Section FuelPreservation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** Increasing fuel preserves the result, including its certificate. *)
Lemma run_normalization_extends_S fuel :
  worker_extends (run_normalization (sq wfΣ) guards fuel)
    (run_normalization (sq wfΣ) guards (S fuel)).
Proof.
  induction fuel as [|fuel IH].
  - intros q result H. discriminate H.
  - cbn [run_normalization]. apply normalization_step_extends. exact IH.
Qed.

Lemma run_normalization_extends fuel later :
  fuel <= later -> worker_extends (run_normalization (sq wfΣ) guards fuel)
    (run_normalization (sq wfΣ) guards later).
Proof.
  intros leq. induction leq as [|later leq IH].
  - intros q result H. exact H.
  - intros q result H.
    exact (run_normalization_extends_S later q result (IH q result H)).
Qed.

Lemma normalize_with_fuel_extends fuel later Γ t A s result :
  fuel <= later ->
  normalize_with_fuel (sq wfΣ) guards fuel Γ t A s = Some result ->
  normalize_with_fuel (sq wfΣ) guards later Γ t A s = Some result.
Proof.
  intros leq H. unfold normalize_with_fuel in *.
  destruct (run_normalization (sq wfΣ) guards fuel (task_type Γ A s))
    as [[nA hA]|] eqn:type_result; [|discriminate H].
  rw (run_normalization_extends fuel later leq _ _ type_result).
  destruct (run_normalization (sq wfΣ) guards fuel (task_term Γ t A nA s hA))
    as [[n hn]|] eqn:term_result; [|discriminate H].
  rw (run_normalization_extends fuel later leq _ _ term_result).
  exact H.
Qed.

(** Separate bounds for the type and term can be combined without changing
    the type certificate supplied to the term task. *)
Lemma normalize_with_fuel_combine type_fuel term_fuel Γ t A s nA hA n hn :
  run_normalization (sq wfΣ) guards type_fuel (task_type Γ A s) = Some (existT _ nA hA) ->
  run_normalization (sq wfΣ) guards term_fuel (task_term Γ t A nA s hA) = Some (existT _ n hn) ->
  normalize_with_fuel (sq wfΣ) guards (Nat.max type_fuel term_fuel) Γ t A s =
    Some {| normalized_term := n; normalized_type := nA; normalization_derivation := hn |}.
Proof.
  intros type_result term_result. unfold normalize_with_fuel.
  rw (run_normalization_extends _ _ (Nat.le_max_l _ _) _ _ type_result).
  rw (run_normalization_extends _ _ (Nat.le_max_r _ _) _ _ term_result).
  reflexivity.
Qed.
End FuelPreservation.

Section TelescopeDefinitions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** A telescope definition costs one traversal step. Its body is substituted
    into the remaining telescope, and is evaluated only if a later argument
    needs it. *)
Lemma run_normalization_arguments_definition fuel Γ na s b A args Δ :
  isSortRel s na.(binder_relevance) ->
  run_normalization (sq wfΣ) guards fuel
    (task_args Γ args (subst_telescope [b] 0 Δ)) <> None ->
  run_normalization (sq wfΣ) guards (S fuel)
    (task_args Γ args (vdef na s b A :: Δ)) <> None.
Proof.
  intros relevant tail.
  cbn [run_normalization normalization_step normalize_arguments vdef].
  destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance))
    as [valid|invalid]; [|contradiction].
  destruct (run_normalization (sq wfΣ) guards fuel
    (task_args Γ args (subst_telescope [b] 0 Δ))) as [[n hn]|];
    [discriminate|contradiction].
Qed.

Definition empty_arguments_termination_statement j : Type :=
  match j with
  | nj_args Γ args Δ _ => args = [] ->
      {fuel : nat & run_normalization (sq wfΣ) guards fuel (task_args Γ args Δ) <> None}
  | _ => unit
  end.

Lemma empty_arguments_termination_certificate j (h : normal_derivation Σ j) :
  empty_arguments_termination_statement j.
Proof.
  induction h; cbn [empty_arguments_termination_statement] in *; try exact tt.
  - intros _. exists 1. discriminate.
  - intros impossible. discriminate impossible.
  - intros empty. destruct (IHh empty) as [fuel tail].
    exists (S fuel). apply run_normalization_arguments_definition; assumption.
Qed.

(** Definition-only telescopes terminate without normalizing their bodies. *)
Lemma empty_arguments_termination Γ Δ n (h : deep_args Σ Γ [] Δ n) :
  {fuel : nat & run_normalization (sq wfΣ) guards fuel (task_args Γ [] Δ) <> None}.
Proof. exact (empty_arguments_termination_certificate _ h eq_refl). Qed.
End TelescopeDefinitions.

Section CertificateAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** A successful head computation reaches the endpoint of any computational
    reduction certificate for the same source. Equality of proof objects is
    unnecessary: the terms themselves agree. *)
Lemma run_normalization_head_endpoint fuel Γ t u result :
  whred Σ Γ t u -> whnf Σ Γ u ->
  run_normalization (sq wfΣ) guards fuel (task_head Γ t) = Some result ->
  result.(head_term) = u.
Proof.
  intros red normal _.
  exact (PCUICDeepNormalDeterminism.deep_red_whnf_unique wfΣ
    result.(head_reduction) result.(head_normal) red normal).
Qed.

Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ).

(** These agreement lemmas justify comparisons against cached forms once
    recursive computations succeed. They do not assume evaluator termination. *)
Lemma computed_type_certificate_agreement Γ A n m s s' s0
    (h : deep_type Σ Γ A n s)
    (certified : TypingCertificates.deep_type Σ Γ A m s') :
  typing Σ Γ A (tSort s0) ->
  normal_form_eqb Σ n m = true × normal_sort_eqb Σ s s' = true.
Proof.
  intro typed.
  pose proof (PCUICComputationalNormalCertification.ComputationalCertification.computational_derivation_certification wfΣ hInj h s0 typed).2 as refined.
  exact (PCUICNormalComplete.deep_type_unique wfΣ hNorm hInj refined certified).
Qed.

Lemma computed_normal_certificate_agreement Γ t A n m nA mA s s'
    (h : deep_normal Σ Γ t n A nA s)
    (certified : TypingCertificates.deep_normal Σ Γ t m A mA s') :
  typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
  normal_form_eqb Σ n m = true × normal_form_eqb Σ nA mA = true
    × normal_sort_eqb Σ s s' = true.
Proof.
  intros typed sorted.
  pose proof (PCUICComputationalNormalCertification.computational_normal_certification
    wfΣ hInj Γ t A n nA s typed sorted h) as refined.
  exact (PCUICNormalComplete.deep_normal_unique wfΣ hNorm hInj refined certified).
Qed.
End CertificateAgreement.
