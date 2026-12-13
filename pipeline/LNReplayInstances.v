(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool PeanoNat.
From Partial Require Import Partial.
Import ListNotations.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Ast TemplateSyntaxSummary.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck.
From MetaRocq.SafeChecker Require TemplateLNKernelConversion TemplateLNKernelTyping
  TemplateLNNatShortcut TemplateNatOracleRegistry TemplateLNReferenceLeaves TemplateLNKernelReadback.
From MetaRocq.Pipeline Require Import LNReplayPolicy.

Module K := TemplateLNKernelReadback.TemplateLNKernelReadback.
Module C := TemplateLNKernelConversion.TemplateLNKernelConversion.
Module T := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module N := TemplateLNNatShortcut.TemplateLNNatShortcut.
Module R := TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.

(** The keys below contain all mathematical arguments of the three operations.
    Native scope and staging further distinguish these keys. A valid closing
    evidence is uniquely determined by the locals and presence of the hint. *)
Record inference_input := Inference {
  declarations : Ast.Env.global_declarations;
  universes : template_universe_comparison;
  policy : R.conversion_policy;
  valid_sort : Sort.t -> bool;
  valid_instance : universes_decl -> Instance.t -> bool;
  guard : T.recursive_guard;
  size : nat; depth : nat; raw : Ast.term; carried : option Ast.term;
  locals : K.context; has_closing : bool
}.

Definition infer q := T.infer_open (declarations q) (universes q) (policy q)
  (valid_sort q) (valid_instance q) (guard q) (size q) (depth q) (raw q) (carried q)
  (locals q) (if has_closing q then Some (exist (K.close_context (locals q)) eq_refl) else None).

Lemma infer_key_exact d u p vs vi g s depth raw carried locals
    (hint : option {closed : Ast.Env.context | closed = K.close_context locals}) :
  T.infer_open d u p vs vi g s depth raw carried locals hint =
  infer (Inference d u p vs vi g s depth raw carried locals (if hint is Some _ then true else false)).
Proof.
  destruct hint as [[closed E]|]; [subst closed|]; reflexivity.
Qed.

Record exposure_input := Exposure {
  exp_decls : Ast.Env.global_declarations; exp_univ : template_universe_comparison;
  exp_unfolds : kername -> bool; exp_locals : K.context;
  exp_rel : relevance; exp_subject : K.term
}.
Definition expose q := C.expose_cached (exp_decls q) (exp_univ q) (exp_unfolds q)
  (exp_locals q) (exp_rel q) (exp_subject q).

Record comparison_input := Comparison {
  cmp_guard : T.recursive_guard; fuel : nat; cmp_decls : Ast.Env.global_declarations; cmp_univ : template_universe_comparison;
  cmp_unfolds : kername -> bool; cmp_sort : Sort.t -> bool;
  cmp_instance : universes_decl -> Instance.t -> bool; cmp_locals : K.context;
  left : K.term; right : K.term
}.
Definition compare q := N.run_short_sorted_cumul (cmp_guard q) (fuel q) (cmp_decls q) (cmp_univ q)
  (cmp_unfolds q) (cmp_sort q) (cmp_instance q) (cmp_locals q) (left q) (right q).
Lemma hinted_key_exact q hint valid :
  N.run_short_sorted_cumul_hinted (cmp_guard q) (fuel q) (cmp_decls q) (cmp_univ q)
    (cmp_unfolds q) (cmp_sort q) (cmp_instance q) hint valid
    (cmp_locals q) (left q) (right q) = compare q.
Proof. apply N.run_short_sorted_cumul_hinted_exact. Qed.

(** A logical interpretation of the native key fields. Environment and
    context identifiers denote immutable values inside the owning scope.
    Parameter tags distinguish the types erased by the OCaml Obj.repr calls. *)
Inductive identity :=
| EnvironmentId (d : Ast.Env.global_declarations) (u : template_universe_comparison)
| ContextId (locals : K.context)
| ClosedId (closed : Ast.Env.context).
Inductive parameter :=
| Unfolds (f : kername -> bool) | Relevance (r : relevance) | Fuel (n : nat)
| ValidSort (f : Sort.t -> bool) | ValidInstance (f : universes_decl -> Instance.t -> bool)
| Policy (p : R.conversion_policy) | Guard (g : T.recursive_guard).
Definition logical_key := @request unit identity parameter nat Ast.term.
Definition logical_request := @Request unit identity parameter nat Ast.term.
Definition exposure_key q : logical_key := logical_request tt
  (EnvironmentId (exp_decls q) (exp_univ q)) (ContextId (exp_locals q))
  [Unfolds (exp_unfolds q); Relevance (exp_rel q)] None (K.syntax (exp_subject q)) None.
Definition comparison_key q : logical_key := logical_request tt
  (EnvironmentId (cmp_decls q) (cmp_univ q)) (ContextId (cmp_locals q))
  [Guard (cmp_guard q); Fuel (fuel q); Unfolds (cmp_unfolds q); ValidSort (cmp_sort q); ValidInstance (cmp_instance q)]
  None (K.syntax (left q)) (Some (K.syntax (right q))).
Definition inference_key q : logical_key := logical_request tt
  (EnvironmentId (declarations q) (universes q)) (ContextId (locals q))
  [Policy (policy q); ValidSort (valid_sort q); ValidInstance (valid_instance q); Guard (guard q)]
  (Some ((size q,depth q), if has_closing q then Some (ClosedId (K.close_context (locals q))) else None))
  (raw q) (carried q).

Lemma exposure_key_inj x y : exposure_key x = exposure_key y -> x = y.
Proof. destruct x as [d u f c r [t]], y as [d' u' f' c' r' [t']]; unfold exposure_key, logical_request; cbn; intro E; injection E; intros; subst; try discriminate; reflexivity. Qed.
Lemma comparison_key_inj x y : comparison_key x = comparison_key y -> x = y.
Proof. destruct x as [g n d u f vs vi c [l] [r]], y as [g' n' d' u' f' vs' vi' c' [l'] [r']];
  unfold comparison_key, logical_request; cbn; intro E; injection E; intros; subst; try discriminate; reflexivity. Qed.
Lemma inference_key_inj x y : inference_key x = inference_key y -> x = y.
Proof.
  destruct x as [d u p vs vi g s h r a c []], y as [d' u' p' vs' vi' g' s' h' r' a' c' []];
    unfold inference_key, logical_request; cbn; intro E; injection E; intros; subst; try discriminate; reflexivity.
Qed.

(** Full and shortcut producers have distinct constructors. The shortcut
    operation itself decides Nat-only vs full from the declarations. *)
Inductive producer := Full (boolean : inductive) | Shortcut.
Record registration_input := Registration {
  reg_decls : Ast.Env.global_declarations; reg_univ : template_universe_comparison;
  reg_sort : Sort.t -> bool; reg_instance : universes_decl -> Instance.t -> bool;
  reg_nat : inductive; reg_producer : producer
}.
Definition register q :=
  match reg_producer q with
  | Full boolean => TemplateNatOracleRegistry.oracle_registration (reg_decls q)
      (reg_univ q) (reg_sort q) (reg_instance q) (reg_nat q) boolean
  | Shortcut => N.shortcut_register (reg_decls q) (reg_univ q) (reg_sort q)
      (reg_instance q) (reg_nat q)
  end.

(** Storage may contain only successful observations of this particular
    reference. For a history of completions, arbitrary clears and evictions,
    every hit is indistinguishable from independently demanding the partial
    result. In particular a hit at a previously undefined request is impossible. *)
Section Exact.
  Context {Q A : Type} (f : Q -> partial A).
  Definition observed q a := hasdef (f q) a.

  Lemma hit_exact eq_key (sound_keys : sound eq_key) table q a :
    history (observed) eq_key table -> table q = Some a ->
    hasdef (f q) a.
  Proof. intros H E. apply (history_valid _ _ sound_keys _ H q a E). Qed.

  (** Interpreting a hit as an immediately completed partial computation
      preserves both definedness and every returned value, including at a
      request for which the reference diverges. *)
  Lemma partial_replay_exact eq_key (sound_keys : sound eq_key) table q verify :
    history observed eq_key table ->
    partial_eq (replay (option_map (@p_ret A) (table q)) verify (fun _ : unit => f q)
      (fun _ s => s) (fun s => s) (fun _ _ s => s) (fun a _ => a) tt)
      (f q).
  Proof.
    intro H. destruct (table q) as [a|] eqn:E; cbn [option_map replay]; try reflexivity.
    destruct verify; [reflexivity|]. destruct (hit_exact _ sound_keys _ _ _ H E) as [D V].
    split.
    - split; [intros _; exact D|intros _; exact I].
    - intros p q'. symmetry. exact (V q').
  Qed.

  Lemma run_exact {S} eq_key (sound_keys : sound eq_key) table q verify (reference : S -> A) store hit check s :
    history observed eq_key table ->
    (forall s', observed q (reference s')) ->
    observed q (replay (table q) verify reference store hit check (fun a _ => a) s).
  Proof. intros H. apply replay_observed. exact (history_valid _ _ sound_keys _ H). Qed.
  (** A complete call either observes the reference (miss, recomputation or
      bypass), or returns the answer at a cache hit. Clears and evictions may
      intervene between calls. A miss may decline to retain its answer. *)
  Section Traces.
    Variable eq_key : Q -> Q -> bool.
    Hypothesis keys_sound : sound eq_key.
    Inductive calls : (Q -> option A) -> list (Q * A) -> Prop :=
    | begin_calls : calls (fun _ => None) []
    | forget_calls t t' log : calls t log ->
        (forall k a, t' k = Some a -> t k = Some a) -> calls t' log
    | reference_call t log q a owner_matches full keep :
        calls t log -> observed q a ->
        calls (retain owner_matches full keep (fun _ _ => None)
          (fun ans t' => insert eq_key t' q ans) a t) ((q,a)::log)
    | cached_call t log q a : calls t log -> t q = Some a -> calls t ((q,a)::log).

    Theorem calls_exact t log : calls t log ->
      history observed eq_key t /\ Forall (fun entry => observed (fst entry) (snd entry)) log.
    Proof.
      induction 1 as [|t t' log C [H L] F|t log q a owner full keep C [H L] O|t log q a C [H L] E].
      - split; constructor.
      - split; [eapply evict; eassumption|assumption].
      - split; [apply retain_history; assumption|constructor; assumption].
      - split; [assumption|constructor; [exact (hit_exact _ keys_sound _ _ _ H E)|assumption]].
    Qed.
  End Traces.
End Exact.

Section InterpretedKeys.
  Variables (id_eq : identity -> identity -> bool)
    (param_eq : parameter -> parameter -> bool) (term_eq : Ast.term -> Ast.term -> bool).
  Hypotheses (id_sound : sound id_eq) (param_sound : sound param_eq) (term_sound : sound term_eq).
  Definition key_matches : logical_key -> logical_key -> bool :=
    matches (fun _ _ : unit => true) id_eq param_eq Nat.eqb term_eq.
  Lemma key_matches_sound : sound key_matches.
  Proof.
    apply matches_sound; auto.
    - intros [] []; reflexivity.
    - intros x y. now rewrite Nat.eqb_eq.
  Qed.
  Definition on_key {Q} (encode : Q -> logical_key) x y := key_matches (encode x) (encode y).
  Lemma on_key_sound {Q} (encode : Q -> logical_key) :
    (forall x y, encode x = encode y -> x = y) -> sound (on_key encode).
  Proof. intros I x y E. apply I, key_matches_sound, E. Qed.

  Definition exposure_replay {S : Type} := @run_exact _ _ expose S (on_key exposure_key)
    (on_key_sound _ exposure_key_inj).
  Definition inference_replay {S : Type} := @run_exact _ _ infer S (on_key inference_key)
    (on_key_sound _ inference_key_inj).
  Definition comparison_replay {S : Type} := @run_exact _ _ compare S (on_key comparison_key)
    (on_key_sound _ comparison_key_inj).
  Definition exposure_partial_eq := @partial_replay_exact _ _ expose (on_key exposure_key)
    (on_key_sound _ exposure_key_inj).
  Definition inference_partial_eq := @partial_replay_exact _ _ infer (on_key inference_key)
    (on_key_sound _ inference_key_inj).
  Definition comparison_partial_eq := @partial_replay_exact _ _ compare (on_key comparison_key)
    (on_key_sound _ comparison_key_inj).
  Definition exposure_trace := @calls_exact _ _ expose (on_key exposure_key)
    (on_key_sound _ exposure_key_inj).
  Definition inference_trace := @calls_exact _ _ infer (on_key inference_key)
    (on_key_sound _ inference_key_inj).
  Definition comparison_trace := @calls_exact _ _ compare (on_key comparison_key)
    (on_key_sound _ comparison_key_inj).
End InterpretedKeys.
Inductive reg_parameter :=
| RegDecls (d : Ast.Env.global_declarations) | RegUniverses (u : template_universe_comparison)
| RegSort (f : Sort.t -> bool) | RegInstance (f : universes_decl -> Instance.t -> bool).
Definition reg_key q : registration_key reg_parameter inductive :=
  let shortcut := match reg_producer q with Full _ => false | Shortcut => true end in
  let boolean := match reg_producer q with Full b => b | Shortcut => TemplateNatOracleProposal.oracle_boolean (reg_nat q) end in
  RegistrationKey _ _ ((shortcut,(RegSort (reg_sort q), RegInstance (reg_instance q))), None)
    (RegDecls (reg_decls q)) (RegUniverses (reg_univ q)) (reg_nat q) boolean.
Lemma reg_key_inj x y : reg_key x = reg_key y -> x = y.
Proof.
  destruct x as [d u s i n [b|]], y as [d' u' s' i' n' [b'|]];
    unfold reg_key; intro E; injection E; intros; subst; try discriminate; reflexivity.
Qed.
Section Registration.
  Variable ptr : reg_parameter -> reg_parameter -> bool.
  Variable name_eq : inductive -> inductive -> bool.
  Definition same_registration x y := registration_matches ptr name_eq (reg_key x) (reg_key y).
  Lemma same_registration_sound : sound ptr -> sound name_eq -> sound same_registration.
  Proof. intros P N x y E. apply reg_key_inj, (registration_matches_sound _ _ P N), E. Qed.
  Definition registration_replay (P : sound ptr) (N : sound name_eq) :=
    @hit_exact _ _ register same_registration (same_registration_sound P N).
  Definition registration_partial_eq (P : sound ptr) (N : sound name_eq) :=
    @partial_replay_exact _ _ register same_registration (same_registration_sound P N).
End Registration.

(** When a native summary reports an exact cutoff, the old supportedness
    predicate gives precisely its threshold. Noncanonical terms never pass.
    The existing representation pass may conservatively return unknown. *)
Lemma canonical_threshold term k :
  TemplateSyntaxSummary.summary_canonical (TemplateSyntaxSummary.syntax_summary term) = true ->
  TemplateSyntaxSharing.syntax_supported k term =
    closed_at (Some (TemplateSyntaxSummary.summary_bound (TemplateSyntaxSummary.syntax_summary term))) k.
Proof.
  intro H. rewrite <- TemplateSyntaxSummary.syntax_summary_exact.
  unfold TemplateSyntaxSummary.summary_check. now rewrite H.
Qed.
