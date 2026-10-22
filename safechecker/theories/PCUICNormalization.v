(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import PCUICEqualityDec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Computation of normalization certificates from annotated syntax

    Fuel bounds every recursive call, including reduction, eta expansion and
    traversal of recursive blocks.  Successful computations carry evidence
    in the computational relation, which has no typing premises. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
  PCUICGlobalEnv PCUICLiftSubst PCUICEquality PCUICWfUniverses
  PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalForms PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion
  PCUICSafeConversionView TemplateAnnotationSearch.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section SyntaxNormalization.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}.
(** The well-formedness certificate is SQUASHED.  It is used twice, both
    times to prove an equality of declarations from the uniqueness of names,
    which is a proposition; nothing the evaluator computes depends on it.
    Keeping it propositional is what lets the environment checker, whose own
    certificates are squashed, call the evaluator at all. *)
Context (wfΣ : ∥ wf Σ ∥).
Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Record computed_head Γ t := {
  head_term : term;
  head_reduction : whred Σ Γ t head_term;
  head_normal : whnf Σ Γ head_term;
  head_source_neutral : option (whne Σ Γ t)
}.
Arguments head_term {Γ t} _.
Arguments head_reduction {Γ t} _.
Arguments head_normal {Γ t} _.
Arguments head_source_neutral {Γ t} _.

Record computed_neutral Γ t := {
  neutral_form : normal_form;
  neutral_type : term;
  neutral_sort : sort;
  neutral_type_form : normal_form;
  neutral_derivation : normal_derivation Σ
    (nj_neutral Γ t neutral_form neutral_type neutral_sort);
  neutral_type_derivation : deep_type_whnf Σ Γ neutral_type neutral_type_form neutral_sort
}.
Arguments neutral_form {Γ t} _.
Arguments neutral_type {Γ t} _.
Arguments neutral_sort {Γ t} _.
Arguments neutral_type_form {Γ t} _.
Arguments neutral_derivation {Γ t} _.
Arguments neutral_type_derivation {Γ t} _.

(** The term task receives the type form computed by the type task.  Reusing
    that certificate avoids recomputing caches and keeps their indices equal. *)
Inductive normalization_task : Type :=
| task_head (Γ : context) (t : term)
| task_type (Γ : context) (A : term) (s : sort)
| task_term Γ (t : term) A nA s (type_form : deep_type Σ Γ A nA s)
| task_neutral (Γ : context) (t : term) (sort_hint : sort)
| task_args (Γ : context) (args : list term) (Δ : context)
| task_spine (Γ : context) (h T : term) (args : list app_annot) (sort_hint : sort)
| task_context (Γ Δ : context)
| task_mfix (Γ Ξ : context) (ds : mfixpoint)
| task_branches (Γ : context) (ci : case_info) (md : mutual_inductive_body)
    (id : one_inductive_body) (p : predicate term) (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)).

Definition normalization_output q : Type :=
  match q with
  | task_head Γ t => computed_head Γ t
  | task_type Γ A s => {nA & deep_type Σ Γ A nA s}
  | task_term Γ t A nA s _ => {n & deep_normal Σ Γ t n A nA s}
  | task_neutral Γ t _ => computed_neutral Γ t
  | task_args Γ args Δ => {n & deep_args Σ Γ args Δ n}
  | task_spine Γ h T args _ => {n & {T' & deep_spine Σ Γ h T args n T'}}
  | task_context Γ Δ => {n & deep_context Σ Γ Δ n}
  | task_mfix Γ Ξ ds => {n & deep_mfix Σ Γ Ξ ds n}
  | task_branches Γ ci md id p k ctors brs =>
      {n & deep_branches Σ Γ ci md id p k ctors brs n}
  end.

Definition normalization_worker := forall q, option (normalization_output q).

Definition reduction_map_statement j : Type :=
  match j with
  | nj_red Γ t u => forall f : term -> term,
      (forall a b, whred1 Σ Γ a b -> whred1 Σ Γ (f a) (f b)) ->
      whred Σ Γ (f t) (f u)
  | _ => unit
  end.

Lemma map_computational_reduction j (h : normal_derivation Σ j) : reduction_map_statement j.
Proof.
  induction h; cbn [reduction_map_statement] in *; try exact tt.
  - intros f step. apply dn_red_refl.
  - intros f step. eapply dn_red_step; [exact (step _ _ h1)|exact (IHh2 f step)].
Defined.

Definition mapped_reduction Γ t u (h : whred Σ Γ t u) f
    (step : forall a b, whred1 Σ Γ a b -> whred1 Σ Γ (f a) (f b)) :
    whred Σ Γ (f t) (f u) := map_computational_reduction _ h f step.

(** Reduction certificates are inspected when another application is added to
    a computed head, so their composition must remain transparent too. *)
Definition append_reduction_statement j : Type :=
  match j with
  | nj_red Γ t u => forall v, whred Σ Γ u v -> whred Σ Γ t v
  | _ => unit
  end.

Lemma append_computational_reduction j (h : normal_derivation Σ j) :
    append_reduction_statement j.
Proof.
  induction h; cbn [append_reduction_statement] in *; try exact tt.
  - intros target suffix_red. exact suffix_red.
  - intros target suffix_red. eapply dn_red_step; [exact h1|exact (IHh2 target suffix_red)].
Defined.

Definition neutral_head_statement j : Type :=
  match j with nj_whnf Γ t => option (whne Σ Γ t) | _ => unit end.

Definition neutral_head_certificate j (h : normal_derivation Σ j) : neutral_head_statement j :=
  match h in normal_derivation _ j0 return neutral_head_statement j0 with
  | dn_whnf_ne Γ t neutral => Some neutral
  | dn_whnf_sort _ _ | dn_whnf_prod _ _ _ _ _ _ | dn_whnf_lambda _ _ _ _ _ _ _
  | dn_whnf_ind _ _ _ _ | dn_whnf_construct _ _ _ _ _
  | dn_whnf_cofix _ _ _ | dn_whnf_cofix_app _ _ _ _ => None
  | _ => tt
  end.

Definition neutral_head Γ t (h : whnf Σ Γ t) : option (whne Σ Γ t) := neutral_head_certificate _ h.

Definition normalized_type_head_statement j : Type :=
  match j with
  | nj_type Γ A nA s => {A' & deep_red_type Σ Γ A A' s * deep_type_whnf Σ Γ A' nA s}
  | _ => unit
  end.

Definition normalized_type_head_certificate j (h : normal_derivation Σ j) : normalized_type_head_statement j :=
  match h in normal_derivation _ j0 return normalized_type_head_statement j0 with
  | dn_type_red Γ A A' nA s red normal => existT _ A' (red, normal)
  | _ => tt
  end.

Definition type_head Γ A nA s (h : deep_type Σ Γ A nA s) :
  {A' & deep_red_type Σ Γ A A' s * deep_type_whnf Σ Γ A' nA s} := normalized_type_head_certificate _ h.

(** This transparent proof reduces to reflexivity with the decomposition.
    An opaque equality here would block the dependent result's computation. *)
Lemma computational_decomposition_rec t l :
  mkApps t l = mkApps (fst (decompose_app_rec t l)) (snd (decompose_app_rec t l)).
Proof.
  revert l. induction t; try reflexivity. intro l. cbn.
  match goal with
  | H : forall l, mkApps ?f l = _ |- mkApps (tApp ?na ?sa ?sb ?A ?B ?f ?a) ?args = _ =>
      exact (H (mk_app_annot na sa sb A B a :: args))
  end.
Defined.

Definition computational_decomposition t :
  t = mkApps (fst (decompose_app t)) (snd (decompose_app t)) := computational_decomposition_rec t [].

Definition expose_neutral Γ t n A s nA
    (h : deep_neutral Σ Γ t n A s) (hA : deep_type Σ Γ A nA s) : computed_neutral Γ t.
Proof.
  destruct (type_head Γ A nA s hA) as [A' [red normal]].
  refine {| neutral_form := n; neutral_type := A'; neutral_sort := s;
    neutral_type_form := nA; neutral_type_derivation := normal |}.
  exact (dn_neutral_red Σ Γ t A A' s n h red).
Defined.

Definition checked_case_constraints ci (p : predicate term) md id :
  option (normal_case_constraints Σ ci p p.(psort) md id).
Proof.
  destruct (check_case_shape (Σ := Σ) ci p md id) as [checked|]; [|exact None].
  destruct checked. refine (Some _). constructor; assumption.
Defined.

Definition checked_irrelevant_case Γ ci p c brs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (constraints : normal_case_constraints Σ ci p p.(psort) md id)
    (irrelevant : id.(ind_relevance) = Irrelevant) :
    option (irrelevant_case_data Σ Γ ci p c brs).
Proof.
  destruct id.(ind_ctors) as [|cd cds] eqn:ctors; [exact None|].
  destruct cds; [|exact None].
  destruct brs as [|br brs]; [exact None|]. destruct brs; [|exact None].
  destruct id.(ind_kelim) as [[| |]|] eqn:elimination;
    [exact None|exact None| |exact None].
  destruct (context_names_dec br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
    as [names|invalid]; [|exact None].
  refine (Some {| ic_mdecl := md; ic_idecl := id; ic_cdecl := cd; ic_branch := br;
    ic_declared := declared; ic_relevance := irrelevant; ic_one_constructor := ctors;
    ic_one_branch := eq_refl; ic_constraints := constraints; ic_branch_context := names |}).
  intros s. rw elimination. reflexivity.
Defined.

Definition normalize_arguments (rec : normalization_worker) Γ args Δ :
    option (normalization_output (task_args Γ args Δ)).
Proof.
  destruct Δ as [|[na [b|] A s] Δ].
  - destruct args; [exact (Some (existT _ nfNil (dn_args_nil Σ Γ)))|exact None].
  - destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance)) as [rel|bad]; [|exact None].
    destruct (rec (task_args Γ args (subst_telescope [b] 0 Δ))) as [[nargs tail]|]; [|exact None].
    exact (Some (existT _ nargs (dn_args_def Σ Γ na s b A args Δ nargs rel tail))).
  - destruct args as [|a args]; [exact None|].
    destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance)) as [rel|bad]; [|exact None].
    destruct (rec (task_type Γ A s)) as [[nA hA]|]; [|exact None].
    destruct (rec (task_term Γ a A nA s hA)) as [[na' ha]|]; [|exact None].
    destruct (rec (task_args Γ args (subst_telescope [a] 0 Δ))) as [[nargs tail]|]; [|exact None].
    exact (Some (existT _ (nfCons na' nargs)
      (dn_args_ass Σ Γ na s A a args Δ nA na' nargs rel hA ha tail))).
Defined.

Definition normalize_context (rec : normalization_worker) Γ Δ :
    option (normalization_output (task_context Γ Δ)).
Proof.
  destruct Δ as [|[na [b|] A s] Δ].
  - exact (Some (existT _ nfNil (dn_context_nil Σ Γ))).
  - destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance)) as [rel|bad]; [|exact None].
    destruct (rec (task_context Γ Δ)) as [[nΔ hΔ]|]; [|exact None].
    destruct (rec (task_type (Γ ,,, Δ) A s)) as [[nA hA]|]; [|exact None].
    destruct (rec (task_term (Γ ,,, Δ) b A nA s hA)) as [[nb hb]|]; [|exact None].
    exact (Some (existT _ (nfCons (nfDef na.(binder_relevance) s nA nb) nΔ)
      (dn_context_def Σ Γ Δ na s b A nΔ nA nb rel hΔ hA hb))).
  - destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance)) as [rel|bad]; [|exact None].
    destruct (rec (task_context Γ Δ)) as [[nΔ hΔ]|]; [|exact None].
    destruct (rec (task_type (Γ ,,, Δ) A s)) as [[nA hA]|]; [|exact None].
    exact (Some (existT _ (nfCons (nfAssum na.(binder_relevance) s nA) nΔ)
      (dn_context_assum Σ Γ Δ na s A nΔ nA rel hΔ hA))).
Defined.

Definition normalize_mfix (rec : normalization_worker) Γ Ξ ds :
    option (normalization_output (task_mfix Γ Ξ ds)).
Proof.
  destruct ds as [|d ds].
  - exact (Some (existT _ nfNil (dn_mfix_nil Σ Γ Ξ))).
  - destruct (Classes.eq_dec (relevance_of_sort d.(dsort)) d.(dname).(binder_relevance))
      as [rel|bad]; [|exact None].
    destruct (rec (task_type Γ d.(dtype) d.(dsort))) as [[nty hty]|]; [|exact None].
    destruct (rec (task_type (Γ ,,, Ξ) (lift0 #|Ξ| d.(dtype)) d.(dsort)))
      as [[nlift hlift]|]; [|exact None].
    destruct (rec (task_term (Γ ,,, Ξ) d.(dbody) (lift0 #|Ξ| d.(dtype)) nlift d.(dsort) hlift))
      as [[nb hb]|]; [|exact None].
    destruct (rec (task_mfix Γ Ξ ds)) as [[nds tail]|]; [|exact None].
    exact (Some (existT _ (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) d.(dsort) nty nb) nds)
      (dn_mfix_cons Σ Γ Ξ d ds nty nlift nb nds rel hty hb tail))).
Defined.

Definition finished_head Γ t (h : whnf Σ Γ t) : computed_head Γ t :=
  {| head_term := t; head_reduction := dn_red_refl Σ Γ t; head_normal := h;
     head_source_neutral := neutral_head Γ t h |}.

Definition source_neutral_statement j : Type :=
  match j with nj_red Γ t u => option (whne Σ Γ u) -> option (whne Σ Γ t) | _ => unit end.

Definition reduction_source_neutral j (h : normal_derivation Σ j) : source_neutral_statement j :=
  match h in normal_derivation _ j0 return source_neutral_statement j0 with
  | dn_red_refl Γ t => fun neutral => neutral
  | dn_red_step Γ t u v step red => fun _ => None
  | _ => tt
  end.

Definition prepend_reduction Γ t u (red : whred Σ Γ t u) (out : computed_head Γ u) :
    computed_head Γ t :=
  {| head_term := out.(head_term);
     head_reduction := append_computational_reduction _ red _ out.(head_reduction);
     head_normal := out.(head_normal);
     head_source_neutral := reduction_source_neutral _ red out.(head_source_neutral) |}.

Definition continue_step (rec : normalization_worker) Γ t u (step : whred1 Σ Γ t u) :
    option (computed_head Γ t) :=
  match rec (task_head Γ u) with
  | Some out => Some (prepend_reduction Γ t u
      (dn_red_step Σ Γ t u u step (dn_red_refl Σ Γ u)) out)
  | None => None
  end.

(** Dispatch a fixpoint after its recursive argument has reached weak-head form. *)
Definition normalize_fix_result (rec : normalization_worker) Γ ds idx args narg fn a
    (unfolding : unfold_fix ds idx = Some (narg, fn))
    (selected : nth_error args narg = Some a)
    (rel : isSortRel a.(aa_sdom) Relevant)
    (normal : whnf Σ Γ a.(aa_arg)) : option (computed_head Γ (mkApps (tFix ds idx) args)).
Proof.
  destruct (is_constructor narg (map aa_arg args)) eqn:constructor.
  - exact (continue_step rec Γ _ _ (dn_fix Σ Γ ds idx args narg fn a
      unfolding constructor selected rel)).
  - destruct (neutral_head Γ _ normal) as [neutral|]; [|exact None].
    assert (selectedTerm : nth_error (map aa_arg args) narg = Some a.(aa_arg)).
    { rw nth_error_map selected. reflexivity. }
    exact (Some (finished_head Γ _ (dn_whnf_ne Σ Γ _
      (dn_whne_fix_stuck Σ Γ ds idx args narg fn a.(aa_arg)
        unfolding selectedTerm neutral)))).
Defined.

(** This equality transports reduction certificates that are inspected by
    [reduction_source_neutral]. It must compute to reflexivity for a concrete
    argument list, including when the recursive argument is already neutral. *)
Fixpoint computational_nth_split {A : Type} (args : list A) (n : nat) (a : A)
    (selected : nth_error args n = Some a) {struct n} :
    args = firstn n args ++ a :: skipn (S n) args.
Proof.
  destruct n as [|n], args as [|x args]; cbn in selected |- *;
    try discriminate selected.
  - injection selected as same. subst x. reflexivity.
  - exact (match computational_nth_split A args n a selected in (_ = xs)
      return x :: args = x :: xs with eq_refl => eq_refl end).
Defined.

Definition normalize_fix_head (rec : normalization_worker) Γ ds idx args :
    option (computed_head Γ (mkApps (tFix ds idx) args)).
Proof.
  destruct (unfold_fix ds idx) as [[narg fn]|] eqn:unfolding.
  - destruct (nth_error args narg) as [a|] eqn:selected.
    + destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Irrelevant) as [irrel|relevant].
      * exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _
          (dn_whne_fix_irrel Σ Γ ds idx args narg fn a unfolding selected irrel)))).
      * destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) Relevant) as [rel|bad]; [|exact None].
        destruct (rec (task_head Γ a.(aa_arg))) as [arg|]; [|exact None].
        pose (pre := firstn narg args). pose (suffix := skipn (S narg) args).
        assert (prelength : #|pre| = narg).
        { unfold pre. rw length_firstn. apply Nat.min_l. pose proof (nth_error_Some_length selected). lia. }
        assert (splitargs : args = pre ++ a :: suffix).
        { exact (computational_nth_split args narg a selected). }
        pose (a' := mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) arg.(head_term)).
        pose (args' := pre ++ a' :: suffix).
        assert (argred : whred Σ Γ (mkApps (tFix ds idx) args) (mkApps (tFix ds idx) args')).
        { rw splitargs. unfold args', a'.
          refine (mapped_reduction Γ a.(aa_arg) arg.(head_term) arg.(head_reduction)
            (fun x => mkApps (tFix ds idx) (pre ++
              mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x :: suffix)) _).
          intros x y step. exact (dn_fix_arg Σ Γ ds idx pre
            (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x)
            suffix y narg fn unfolding prelength rel step). }
        assert (selected' : nth_error args' narg = Some a').
        { unfold args'. rw -prelength nth_error_app2; try lia. rw Nat.sub_diag. reflexivity. }
        exact (option_map (prepend_reduction Γ _ _ argred)
          (normalize_fix_result rec Γ ds idx args' narg fn a'
            unfolding selected' rel arg.(head_normal))).
    + assert (absent : nth_error (map aa_arg args) narg = None) by now rw nth_error_map selected.
      exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _
        (dn_whne_fix_short Σ Γ ds idx args narg fn unfolding absent)))).
  - destruct args; [|exact None].
    exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _ (dn_whne_fix_undef Σ Γ ds idx unfolding)))).
Defined.

Definition normalize_recursive_head (rec : normalization_worker) Γ t : option (computed_head Γ t).
Proof.
  pose proof (computational_decomposition t) as decomposition.
  destruct (decompose_app t) as [h args]. cbn in decomposition. rw decomposition.
  exact (match h as h0 return option (computed_head Γ (mkApps h0 args)) with
    | tFix ds idx => normalize_fix_head rec Γ ds idx args
    | tCoFix ds idx => Some (finished_head _ _ (dn_whnf_cofix_app Σ Γ ds idx args))
    | _ => None
    end).
Defined.

(** Dispatch an application after its function reaches weak-head form. *)
Definition normalize_application_endpoint (rec : normalization_worker)
    Γ na sa sb A B f a (normal : whnf Σ Γ f) :
    option (computed_head Γ (tApp na sa sb A B f a)).
Proof.
  destruct (direct_head_step (Σ := Σ) Γ (tApp na sa sb A B f a)) as [[u step]|].
  - exact (continue_step rec Γ _ u step.(shallow_derivation)).
  - destruct (isFixApp f) eqn:isfix.
    + exact (normalize_recursive_head rec Γ (tApp na sa sb A B f a)).
    + destruct (neutral_head Γ f normal) as [neutral|].
      * exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _
          (dn_whne_app Σ Γ na sa sb A B f a neutral isfix)))).
      * exact (normalize_recursive_head rec Γ (tApp na sa sb A B f a)).
Defined.

Definition normalize_application_head (rec : normalization_worker) Γ na sa sb A B f a :
    option (computed_head Γ (tApp na sa sb A B f a)).
Proof.
  destruct (rec (task_head Γ f)) as [head|]; [|exact None].
  pose (f' := head.(head_term)).
  assert (prefix : whred Σ Γ (tApp na sa sb A B f a) (tApp na sa sb A B f' a)).
  { refine (mapped_reduction Γ f f' head.(head_reduction) (fun x => tApp na sa sb A B x a) _).
    intros x y step. now apply dn_step_app. }
  exact (option_map (prepend_reduction Γ _ _ prefix)
    (normalize_application_endpoint rec Γ na sa sb A B f' a head.(head_normal))).
Defined.

Definition normalize_projection_other (rec : normalization_worker) Γ p u pars s c
    (normal : whnf Σ Γ c) : option (computed_head Γ (tProj p u pars s c)).
Proof.
  destruct (neutral_head Γ c normal) as [neutral|].
  - exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _ (dn_whne_proj Σ Γ p u pars s c neutral)))).
  - pose proof (computational_decomposition c) as decomposition.
    destruct (decompose_app c) as [h args]. cbn in decomposition. rw decomposition.
    refine (match h as h0 return option (computed_head Γ (tProj p u pars s (mkApps h0 args))) with
      | tCoFix ds idx => _
      | _ => None end).
    destruct (unfold_cofix ds idx) as [[narg fn]|] eqn:unfolding; [|exact None].
    exact (continue_step rec Γ _ _ (dn_cofix_proj Σ Γ p u pars s ds idx args narg fn unfolding)).
Defined.

(** Dispatch a projection after its scrutinee reaches weak-head form. *)
Definition normalize_projection_endpoint (rec : normalization_worker) Γ p u pars s c
    (normal : whnf Σ Γ c) : option (computed_head Γ (tProj p u pars s c)).
Proof.
  refine (match c as c0 return whnf Σ Γ c0 -> option (computed_head Γ (tProj p u pars s c0)) with
    | tConstruct ind k u' args => fun normal => _
    | c0 => fun normal => normalize_projection_other rec Γ p u pars s c0 normal
    end normal).
  destruct (computable_eq_dec ind p.(proj_ind)) as [same|bad]; [|exact None].
  destruct k; [|exact None].
  destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:selected; [|exact None].
  refine (when_verified (normal_form_eqb Σ (normal_instance u) (normal_instance u')) _).
  intro instances.
  assert (step : whred1 Σ Γ (tProj p u pars s (tConstruct ind 0 u' args)) arg).
  { subst ind. exact (dn_proj Σ Γ p u pars s args u' arg selected instances). }
  exact (continue_step rec Γ _ arg step).
Defined.

Definition normalize_projection_head (rec : normalization_worker) Γ p u pars s c :
    option (computed_head Γ (tProj p u pars s c)).
Proof.
  destruct (rec (task_head Γ c)) as [head|]; [|exact None].
  pose (c' := head.(head_term)).
  assert (prefix : whred Σ Γ (tProj p u pars s c) (tProj p u pars s c')).
  { refine (mapped_reduction Γ c c' head.(head_reduction) (fun x => tProj p u pars s x) _).
    intros x y step. now apply dn_step_proj. }
  exact (option_map (prepend_reduction Γ _ _ prefix)
    (normalize_projection_endpoint rec Γ p u pars s c' head.(head_normal))).
Defined.

(** Relevant cases on a nonconstructor weak-head scrutinee are stuck only
    when the scrutinee is neutral. CoFix scrutinees cannot be well typed:
    case analysis forbids CoFinite families. *)
Definition normalize_case_other (rec : normalization_worker) Γ ci p c brs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (relevance : id.(ind_relevance) = Relevant)
    (normal : whnf Σ Γ c) : option (computed_head Γ (tCase ci p c brs)).
Proof.
  destruct (neutral_head Γ c normal) as [neutral|].
  - exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _
      (dn_whne_case Σ Γ ci p c brs md id declared relevance neutral)))).
  - exact None.
Defined.

(** Dispatch a relevant case after its scrutinee reaches weak-head form. *)
Definition normalize_case_endpoint (rec : normalization_worker) Γ ci p c brs md id
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (relevance : id.(ind_relevance) = Relevant) (normal : whnf Σ Γ c) :
    option (computed_head Γ (tCase ci p c brs)).
Proof.
  refine (match c as c0 return whnf Σ Γ c0 -> option (computed_head Γ (tCase ci p c0 brs)) with
  | tConstruct ind k u args => fun normal => _
  | c0 => fun normal => normalize_case_other rec Γ ci p c0 brs md id declared relevance normal
  end normal).
  destruct (computable_eq_dec ind ci.(ci_ind)) as [same|bad]; [|exact None].
  destruct (nth_error brs k) as [br|] eqn:selected; [|exact None].
  destruct (Nat.eq_dec #|args| (ci.(ci_npar) + context_assumptions br.(bcontext))) as [length|bad]; [|exact None].
  refine (when_verified (normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst))) _).
  intro instances.
  assert (step : whred1 Σ Γ (tCase ci p (tConstruct ind k u args) brs)
      (iota_red ci.(ci_npar) p args br)).
  { subst ind. exact (dn_iota Σ Γ ci k u args p brs br md id declared relevance selected length instances). }
  exact (continue_step rec Γ _ _ step).
Defined.

(** Compare the two guard types of an irrelevant singleton case. *)
Definition normalize_irrelevant_case_head (rec : normalization_worker) Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) : option (computed_head Γ (tCase ci p c brs)).
Proof.
  destruct (rec (task_type (ic_context data) (ic_left data) p.(psort))) as [[nl left]|]; [|exact None].
  destruct (rec (task_type (ic_context data) (ic_right data) p.(psort))) as [[nr right]|]; [|exact None].
  destruct (normal_case_guard Σ (ic_cdecl data) nl nr) eqn:equal.
  - exact (continue_step rec Γ _ _ (dn_iota_irrel Σ Γ ci p c brs data nl nr left right equal)).
  - exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _
      (dn_whne_case_irrel Σ Γ ci p c brs data nl nr left right equal)))).
Defined.

Definition normalize_case_head (rec : normalization_worker) Γ ci p c brs :
    option (computed_head Γ (tCase ci p c brs)).
Proof.
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
  assert (declared : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct id.(ind_relevance) eqn:relevance.
  - destruct (rec (task_head Γ c)) as [head|]; [|exact None].
    pose (c' := head.(head_term)).
    assert (prefix : whred Σ Γ (tCase ci p c brs) (tCase ci p c' brs)).
    { refine (mapped_reduction Γ c c' head.(head_reduction) (fun x => tCase ci p x brs) _).
      intros x y step. eapply dn_step_case; eassumption. }
    refine (option_map (prepend_reduction Γ _ _ prefix) _).
    exact (normalize_case_endpoint rec Γ ci p c' brs md id declared relevance head.(head_normal)).
  - destruct id.(ind_ctors) as [|cd cds] eqn:constructors.
    + destruct brs; [|exact None].
      exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _
        (dn_whne_case_empty Σ Γ ci p c [] md id declared relevance constructors eq_refl)))).
    + destruct (checked_case_constraints ci p md id) as [constraints|]; [|exact None].
      destruct (checked_irrelevant_case Γ ci p c brs md id declared constraints relevance) as [data|]; [|exact None].
      exact (normalize_irrelevant_case_head rec Γ ci p c brs data).
Defined.

Definition normalize_head (rec : normalization_worker) Γ t : option (computed_head Γ t).
Proof.
  destruct (direct_head_step (Σ := Σ) Γ t) as [[u step]|].
  - exact (continue_step rec Γ t u step.(shallow_derivation)).
  - refine (match t as t0 return option (computed_head Γ t0) with
      | tRel i => _
      | tConst c u => _
      | tSort s => Some (finished_head _ _ (dn_whnf_sort Σ Γ s))
      | tProd na sa sb A B => Some (finished_head _ _ (dn_whnf_prod Σ Γ na sa sb A B))
      | tLambda na sa sb A B b => Some (finished_head _ _ (dn_whnf_lambda Σ Γ na sa sb A B b))
      | tInd i u args => Some (finished_head _ _ (dn_whnf_ind Σ Γ i u args))
      | tConstruct i k u args => Some (finished_head _ _ (dn_whnf_construct Σ Γ i k u args))
      | tApp na sa sb A B f a => normalize_application_head rec Γ na sa sb A B f a
      | tProj p u pars s c => normalize_projection_head rec Γ p u pars s c
      | tCase ci p c brs => normalize_case_head rec Γ ci p c brs
      | tFix ds idx => normalize_fix_head rec Γ ds idx []
      | tCoFix ds idx => Some (finished_head _ _ (dn_whnf_cofix Σ Γ ds idx))
      | _ => None end).
    + destruct (nth_error Γ i) as [decl|] eqn:lookup; [|exact None].
      destruct decl as [na [b|] A s]; [exact None|].
      refine (Some (finished_head _ _ (dn_whnf_ne Σ _ _ (dn_whne_rel Σ Γ i _)))).
      now rw lookup.
    + destruct (lookup_constant Σ c) as [decl|] eqn:lookup; [|exact None].
      destruct decl.(cst_body) as [body|] eqn:opaque; [exact None|].
      assert (declared : declared_constant Σ c decl).
      { apply declared_constant_from_gen. now apply lookup_constant_declared_gen. }
      exact (Some (finished_head _ _ (dn_whnf_ne Σ _ _ (dn_whne_const Σ Γ c u decl declared opaque)))).
Defined.

Definition normalize_spine (rec : normalization_worker) Γ h T args hint :
    option (normalization_output (task_spine Γ h T args hint)).
Proof.
  destruct args as [|a args].
  - exact (Some (existT _ nfNil (existT _ T (dn_spine_nil Σ Γ h T)))).
  - pose (S := Sort.sort_of_product a.(aa_sdom) a.(aa_scod)).
    destruct (Classes.eq_dec (relevance_of_sort a.(aa_sdom)) a.(aa_name).(binder_relevance)) as [rel|bad]; [|exact None].
    destruct (rec (task_type Γ T S)) as [[nT hT]|]; [|exact None].
    destruct (rec (task_type Γ a.(aa_dom) a.(aa_sdom))) as [[nA hA]|]; [|exact None].
    destruct (rec (task_type (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom)) a.(aa_cod) a.(aa_scod)))
      as [[nB hB]|]; [|exact None].
    refine (when_verified (normal_form_eqb Σ nT
      (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB)) _).
    intro equal.
    destruct (rec (task_term Γ a.(aa_arg) a.(aa_dom) nA a.(aa_sdom) hA)) as [[narg harg]|]; [|exact None].
    (* the spine continues at the codomain of the product the incoming type
       reduces to, as an algorithm that infers the head's type computes it,
       so the argument is also normalized at that product's domain *)
    destruct (rec (task_head Γ T)) as [[W reduction normal _]|]; [|exact None].
    refine (match W as W0 return whred Σ Γ T W0 -> whnf Σ Γ W0 ->
        option (normalization_output (task_spine Γ h T (a :: args) hint)) with
      | tProd na' sA' sB' A' B' => fun reduction normal => _
      | _ => fun _ _ => None end reduction normal).
    pose proof (dn_red_type Σ Γ T (tProd na' sA' sB' A' B') S reduction normal) as red.
    destruct (rec (task_type Γ A' sA')) as [[nA' hA']|]; [|exact None].
    destruct (rec (task_term Γ a.(aa_arg) A' nA' sA' hA')) as [[narg' harg']|]; [|exact None].
    destruct (rec (task_spine Γ
      (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
      (subst0 [a.(aa_arg)] B') args hint)) as [[nargs [T' tail]]|]; [|exact None].
    exact (Some (existT _ (nfCons (nfArg a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB narg) nargs)
      (existT _ T' (dn_spine_cons Σ Γ h a args nA nB narg nargs T' T nT S
        na' sA' sB' A' B' nA' narg'
        (normal_sort_eqb_refl Σ S) hT rel hA hB equal harg red hA' harg' tail)))).
Defined.

Definition normalize_branches (rec : normalization_worker) Γ ci md id p k ctors brs :
    option (normalization_output (task_branches Γ ci md id p k ctors brs)).
Proof.
  destruct ctors as [|cd ctors].
  - destruct brs; [|exact None].
    exact (Some (existT _ nfNil (dn_branches_nil Σ Γ ci md id p k))).
  - destruct brs as [|br brs]; [exact None|].
    destruct (context_names_dec br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) as [names|bad]; [|exact None].
    pose (cbty := case_branch_type ci.(ci_ind) md id p br (case_predicate_term ci md id p) k cd).
    destruct (rec (task_context Γ cbty.1)) as [[nctx hctx]|]; [|exact None].
    destruct (rec (task_type (Γ ,,, cbty.1) cbty.2 p.(psort))) as [[nty hty]|]; [|exact None].
    destruct (rec (task_term (Γ ,,, cbty.1) br.(bbody) cbty.2 nty p.(psort) hty)) as [[nb hb]|]; [|exact None].
    destruct (rec (task_branches Γ ci md id p (S k) ctors brs)) as [[nbs tail]|]; [|exact None].
    exact (Some (existT _ (nfCons (nfBranch nctx nty nb) nbs)
      (dn_branches_cons Σ Γ ci md id p k cd ctors br brs p.(psort) nctx nty nb nbs
        names (normal_sort_eqb_refl Σ p.(psort)) hctx hty hb tail))).
Defined.

Definition normalize_type_neutral (rec : normalization_worker) Γ A s :
    option ({nA & deep_type_whnf Σ Γ A nA s}).
Proof.
  destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [sorted|bad]; [|exact None].
  destruct (rec (task_neutral Γ A (Sort.super s))) as [[nf T S nT neutral hT]|]; [|exact None].
  refine (match T as T0 return deep_neutral Σ Γ A nf T0 S ->
    option ({nA & deep_type_whnf Σ Γ A nA s}) with
    | tSort s' => fun hn => _
    | _ => fun _ => None end neutral).
  refine (when_verified (normal_sort_eqb Σ S (Sort.super s')) _). intro sortType.
  refine (when_verified (normal_sort_eqb Σ s s') _). intro sortTerm.
  exact (Some (existT _ nf (dn_type_neutral Σ Γ A nf s s' S sorted sortType
    (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne hn) hn sortTerm))).
Defined.

Definition normalize_type_head (rec : normalization_worker) Γ A s :
    option ({nA & deep_type_whnf Σ Γ A nA s}).
Proof.
  refine (match A as A0 return option ({nA & deep_type_whnf Σ Γ A0 nA s}) with
    | tSort r => _
    | tProd na sa sb D C => _
    | tInd ind u args => _
    | A0 => normalize_type_neutral rec Γ A0 s end).
  - destruct (decide_reflected (wf_sort_reflect Σ (s := r))) as [hr|bad]; [|exact None].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [hs|bad]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ s (Sort.super r)) _). intro equal.
    exact (Some (existT _ (nfSort r) (dn_type_sort Σ Γ r s hr hs equal))).
  - destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [hs|bad]; [|exact None].
    destruct (Classes.eq_dec (relevance_of_sort sa) na.(binder_relevance)) as [rel|bad]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ s (Sort.sort_of_product sa sb)) _). intro equal.
    destruct (rec (task_type Γ D sa)) as [[nD hD]|]; [|exact None].
    destruct (rec (task_type (Γ ,, vass na sa D) C sb)) as [[nC hC]|]; [|exact None].
    exact (Some (existT _ (nfProd na.(binder_relevance) sa sb nD nC)
      (dn_type_prod Σ Γ na sa sb D C s nD nC hs rel equal hD hC))).
  - destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
    assert (declared : declared_inductive Σ ind md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [instance|bad]; [|exact None].
    destruct (decide_reflected (wf_sort_reflect Σ (s := s))) as [hs|bad]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ s id.(ind_sort)@[u]) _). intro equal.
    destruct (rec (task_args Γ args (List.rev (ind_telescope md id u)))) as [[nargs hargs]|]; [|exact None].
    exact (Some (existT _ (nfInd ind (normal_instance u) nargs)
      (dn_type_ind Σ Γ ind u args md id s nargs declared instance hs equal hargs))).
Defined.

Definition normalize_type (rec : normalization_worker) Γ A s :
    option (normalization_output (task_type Γ A s)).
Proof.
  destruct (rec (task_head Γ A)) as [head|]; [|exact None].
  destruct (normalize_type_head rec Γ head.(head_term) s) as [[nA normal]|]; [|exact None].
  exact (Some (existT _ nA (dn_type_red Σ Γ A head.(head_term) nA s
    (dn_red_type Σ Γ A head.(head_term) s head.(head_reduction) head.(head_normal)) normal))).
Defined.

Definition type_sort_statement j : Type :=
  match j with
  | nj_type Γ A nA s | nj_type_whnf Γ A nA s => wf_sort Σ s
  | _ => unit
  end.

Lemma computed_type_sort_wf j (h : normal_derivation Σ j) : type_sort_statement j.
Proof. induction h; cbn [type_sort_statement] in *; try exact tt; assumption. Defined.

Definition type_head_statement j : Type :=
  match j with nj_type_whnf Γ A _ _ => whnf Σ Γ A | _ => unit end.

Lemma computed_type_head_whnf j (h : normal_derivation Σ j) : type_head_statement j.
Proof.
  induction h; cbn [type_head_statement] in *; try exact tt.
  - apply dn_whnf_sort.
  - apply dn_whnf_prod.
  - apply dn_whnf_ind.
  - now apply dn_whnf_ne.
Defined.

Definition lift_computed_type Γ A nA s (h : deep_type_whnf Σ Γ A nA s) : deep_type Σ Γ A nA s :=
  dn_type_red Σ Γ A A nA s
    (dn_red_type Σ Γ A A s (dn_red_refl Σ Γ A) (computed_type_head_whnf _ h)) h.

Definition original_neutral (rec : normalization_worker) Γ t : option (whne Σ Γ t).
Proof.
  destruct (rec (task_head Γ t)) as [out|]; [|exact None].
  exact out.(head_source_neutral).
Defined.

Definition finish_neutral (rec : normalization_worker) Γ t n A s
    (h : deep_neutral Σ Γ t n A s) : option (computed_neutral Γ t).
Proof.
  destruct (rec (task_type Γ A s)) as [[nA hA]|]; [|exact None].
  exact (Some (expose_neutral Γ t n A s nA h hA)).
Defined.

Definition normalize_fix_neutral (rec : normalization_worker) Γ t (hint : sort) :
    option (computed_neutral Γ t).
Proof.
  pose proof (computational_decomposition t) as decomposition.
  destruct (decompose_app t) as [h args]. cbn in decomposition. rw decomposition.
  refine (match h as h0 return option (computed_neutral Γ (mkApps h0 args)) with
    | tFix ds idx => _
    | _ => None end).
  destruct (nth_error ds idx) as [decl|] eqn:selected; [|exact None].
  destruct (guards Fix Γ ds) as [guarded|bad]; [|exact None].
  refine (when_verified (wf_fixpoint Σ ds) _). intro wellformed.
  destruct (original_neutral rec Γ (mkApps (tFix ds idx) args)) as [neutral|]; [|exact None].
  destruct (rec (task_mfix Γ (fix_context ds) ds)) as [[nds hds]|]; [|exact None].
  destruct (rec (task_spine Γ (tFix ds idx) decl.(dtype) args hint)) as [[nargs [A spine]]|]; [|exact None].
  destruct (rec (task_type Γ A hint)) as [[nA hA]|]; [|exact None].
  exact (Some (expose_neutral Γ _ (nfFix idx nds nargs) A hint nA
    (dn_neutral_fix Σ Γ ds idx decl args A nds nargs hint nA
      selected guarded wellformed neutral hds spine hA) hA)).
Defined.

Definition normalize_application_neutral (rec : normalization_worker) Γ na sa sb A B f a :
    option (computed_neutral Γ (tApp na sa sb A B f a)).
Proof.
  destruct (original_neutral rec Γ (tApp na sa sb A B f a)) as [neutral|]; [|exact None].
  refine (when_verified (negb (isFixApp f)) _). intro notfix.
  apply negb_true_iff in notfix.
  destruct (Classes.eq_dec (relevance_of_sort sa) na.(binder_relevance)) as [rel|bad]; [|exact None].
  destruct (rec (task_neutral Γ f (Sort.sort_of_product sa sb))) as [[nf Tf S nTf head hTf]|]; [|exact None].
  refine (match Tf as T0 return deep_neutral Σ Γ f nf T0 S ->
    deep_type_whnf Σ Γ T0 nTf S -> option (computed_neutral Γ (tApp na sa sb A B f a)) with
    | tProd na' sa' sb' A' B' => fun hf hT => _
    | _ => fun _ _ => None end head hTf).
  refine (when_verified (normal_sort_eqb Σ S (Sort.sort_of_product sa sb)) _). intro sorts.
  destruct (rec (task_type Γ A sa)) as [[nA hA]|]; [|exact None].
  destruct (rec (task_type (Γ ,, vass na sa A) B sb)) as [[nB hB]|]; [|exact None].
  refine (when_verified (normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sa sb nA nB)) _). intro types.
  destruct (rec (task_term Γ a A nA sa hA)) as [[narg harg]|]; [|exact None].
  (* the result type is read off the head's product, so the argument is also
     normalized at that product's domain *)
  destruct (rec (task_type Γ A' sa')) as [[nA' hA']|]; [|exact None].
  destruct (rec (task_term Γ a A' nA' sa' hA')) as [[narg' harg']|]; [|exact None].
  refine (finish_neutral rec Γ _ (nfApp na.(binder_relevance) sa sb nf nA nB narg) (subst0 [a] B') sb' _).
  exact (dn_neutral_app Σ Γ na sa sb A B f a S nf nA nB narg na' sa' sb' A' B' nTf narg' nA'
    neutral notfix rel (computed_type_sort_wf _ hT) sorts hf
    (lift_computed_type Γ _ nTf S hT) hA hB types harg harg').
Defined.

Definition normalize_projection_neutral (rec : normalization_worker) Γ p u params s c :
    option (computed_neutral Γ (tProj p u params s c)).
Proof.
  destruct (lookup_projection Σ p) as [[[[md id] cd] pd]|] eqn:lookup; [|exact None].
  destruct (Nat.eq_dec md.(ind_npars) p.(proj_npars)) as [npars|bad]; [|exact None].
  assert (declared : declared_projection Σ p md id cd pd).
  { apply declared_projection_from_gen. eapply lookup_projection_declared_gen; eassumption. }
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [instance|bad]; [|exact None].
  destruct (Nat.eq_dec #|params| md.(ind_npars)) as [length|bad]; [|exact None].
  destruct (original_neutral rec Γ (tProj p u params s c)) as [neutral|]; [|exact None].
  pose (sr := id.(ind_sort)@[u]).
  destruct (rec (task_type Γ (tInd p.(proj_ind) u params) sr)) as [[nI hI]|]; [|exact None].
  destruct (rec (task_args Γ params (List.rev (subst_instance u md.(ind_params))))) as [[nparams hparams]|]; [|exact None].
  destruct (rec (task_neutral Γ c sr)) as [[nc Tc src nTc hc hTc]|]; [|exact None].
  refine (match Tc as T0 return deep_neutral Σ Γ c nc T0 src ->
    deep_type_whnf Σ Γ T0 nTc src -> option (computed_neutral Γ (tProj p u params s c)) with
    | tInd ind u' args => fun hscr hType => _
    | _ => fun _ _ => None end hc hTc).
  refine (when_verified (normal_sort_eqb Σ src sr) _). intro sorts.
  refine (when_verified (normal_form_eqb Σ nI nTc) _). intro types.
  pose (field := subst0 (c :: List.rev params) pd.(proj_type)@[u]).
  destruct (rec (task_type Γ field s)) as [[nfield hfield]|]; [|exact None].
  refine (when_verified (normal_sort_eqb Σ pd.(proj_sort)@[u] s) _). intro fieldSort.
  apply normal_sort_eqb_spec in fieldSort.
  (* the result type is read off the scrutinee's own type, as an algorithm that
     infers it computes it, so the field type is also normalized there *)
  refine (when_verified (eqb ind p.(proj_ind)) _). intro family. apply eqb_eq in family.
  (* transport the two derivations rather than the continuation, which keeps
     the computation a plain chain of queries *)
  pose proof (eq_rect _ (fun i => deep_neutral Σ Γ c nc (tInd i u' args) src) hscr _ family)
    as scrutinee.
  pose proof (eq_rect _ (fun i => deep_type_whnf Σ Γ (tInd i u' args) nTc src) hType _ family)
    as scrutineeType.
  destruct (Nat.eq_dec #|args| md.(ind_npars)) as [count|bad]; [|exact None].
  pose (read := subst0 (c :: List.rev args) pd.(proj_type)@[u']).
  destruct (rec (task_type Γ read s)) as [[nread hread]|]; [|exact None].
  exact (Some (expose_neutral Γ _ (nfProj p (normal_instance u) nparams s nc) read s nread
    (dn_neutral_proj Σ Γ p u params s c md id cd pd sr nI nparams nc nfield
      u' args src nTc nread declared instance length neutral hI hparams sorts scrutinee
      (lift_computed_type Γ _ nTc src scrutineeType) types hfield fieldSort count hread) hread)).
Defined.

Record computed_case Γ ci md id p brs := {
  case_args_form : normal_form;
  case_context_form : normal_form;
  case_return_form : normal_form;
  case_branches_form : normal_form;
  case_args_derivation : deep_args Σ Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope md id p.(puinst))) case_args_form;
  case_context_derivation : deep_context Σ Γ (case_predicate_context ci.(ci_ind) md id p) case_context_form;
  case_return_derivation : deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p)
    p.(preturn) case_return_form p.(psort);
  case_branches_derivation : deep_branches Σ Γ ci md id p 0 id.(ind_ctors) brs case_branches_form
}.
Arguments case_args_form {Γ ci md id p brs} _.
Arguments case_context_form {Γ ci md id p brs} _.
Arguments case_return_form {Γ ci md id p brs} _.
Arguments case_branches_form {Γ ci md id p brs} _.
Arguments case_args_derivation {Γ ci md id p brs} _.
Arguments case_context_derivation {Γ ci md id p brs} _.
Arguments case_return_derivation {Γ ci md id p brs} _.
Arguments case_branches_derivation {Γ ci md id p brs} _.

Definition normalize_case_components (rec : normalization_worker) Γ ci md id p brs :
    option (computed_case Γ ci md id p brs).
Proof.
  destruct (rec (task_args Γ (p.(pparams) ++ p.(pindices)) (List.rev (ind_telescope md id p.(puinst)))))
    as [[nparams hparams]|]; [|exact None].
  destruct (rec (task_context Γ (case_predicate_context ci.(ci_ind) md id p))) as [[nctx hctx]|]; [|exact None].
  destruct (rec (task_type (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) p.(psort)))
    as [[nret hret]|]; [|exact None].
  destruct (rec (task_branches Γ ci md id p 0 id.(ind_ctors) brs)) as [[nbs hbs]|]; [|exact None].
  exact (Some {| case_args_form := nparams; case_context_form := nctx; case_return_form := nret;
    case_branches_form := nbs; case_args_derivation := hparams; case_context_derivation := hctx;
    case_return_derivation := hret; case_branches_derivation := hbs |}).
Defined.

Definition normalize_irrelevant_case_neutral (rec : normalization_worker) Γ ci p c brs
    (data : irrelevant_case_data Σ Γ ci p c brs) : option (computed_neutral Γ (tCase ci p c brs)).
Proof.
  destruct (rec (task_type (ic_context data) (ic_left data) p.(psort))) as [[nl hl]|]; [|exact None].
  destruct (rec (task_type (ic_context data) (ic_right data) p.(psort))) as [[nr hr]|]; [|exact None].
  refine (when_verified (negb (normal_case_guard Σ (ic_cdecl data) nl nr)) _). intro different.
  apply negb_true_iff in different.
  destruct (normalize_case_components rec Γ ci data.(ic_mdecl) data.(ic_idecl) p brs) as [components|]; [|exact None].
  pose (I := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))).
  destruct (rec (task_type Γ I sSProp)) as [[nI hI]|]; [|exact None].
  destruct (rec (task_term Γ c I nI sSProp hI)) as [[nc hc]|]; [|exact None].
  assert (branches : deep_branches Σ Γ ci data.(ic_mdecl) data.(ic_idecl) p 0
      [data.(ic_cdecl)] [data.(ic_branch)] components.(case_branches_form)).
  { rw -data.(ic_one_constructor) -data.(ic_one_branch). exact components.(case_branches_derivation). }
  refine (finish_neutral rec Γ _
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort) (normal_instance p.(puinst))
      components.(case_args_form) components.(case_context_form) components.(case_return_form)
      components.(case_branches_form) nc (nfCons nl (nfCons nr nfNil)))
    (case_result_type ci data.(ic_mdecl) data.(ic_idecl) p p.(pindices) c) p.(psort) _).
  exact (dn_neutral_case_irrel Σ Γ ci p c brs data nl nr
    components.(case_args_form) components.(case_context_form) components.(case_return_form)
    components.(case_branches_form) nc nI p.(psort) hl hr different data.(ic_constraints)
    components.(case_args_derivation) components.(case_context_derivation) components.(case_return_derivation) branches hc).
Defined.

Definition normalize_case_neutral (rec : normalization_worker) Γ ci p c brs :
    option (computed_neutral Γ (tCase ci p c brs)).
Proof.
  destruct (lookup_inductive Σ ci.(ci_ind)) as [[md id]|] eqn:lookup; [|exact None].
  assert (declared : declared_inductive Σ ci.(ci_ind) md id).
  { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
  destruct (checked_case_constraints ci p md id) as [constraints|]; [|exact None].
  destruct id.(ind_relevance) eqn:relevance.
  - destruct (original_neutral rec Γ (tCase ci p c brs)) as [neutral|]; [|exact None].
    destruct (normalize_case_components rec Γ ci md id p brs) as [components|]; [|exact None].
    pose (sI := id.(ind_sort)@[p.(puinst)]).
    pose (I := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))).
    destruct (normalize_type_head rec Γ I sI) as [[nI hI]|]; [|exact None].
    destruct (rec (task_neutral Γ c sI)) as [[nc Tc si nTc hc hTc]|]; [|exact None].
    refine (match Tc as T0 return deep_neutral Σ Γ c nc T0 si -> deep_type_whnf Σ Γ T0 nTc si ->
      option (computed_neutral Γ (tCase ci p c brs)) with
      | tInd ind u args => fun hscr hType => _
      | _ => fun _ _ => None end hc hTc).
    refine (when_verified (normal_sort_eqb Σ si sI) _). intro sorts.
    refine (when_verified (normal_form_eqb Σ nI nTc) _). intro types.
    refine (finish_neutral rec Γ _
      (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort) (normal_instance p.(puinst))
        components.(case_args_form) components.(case_context_form) components.(case_return_form)
        components.(case_branches_form) nc nfNil)
      (case_result_type ci md id p p.(pindices) c) p.(psort) _).
    exact (dn_neutral_case Σ Γ ci p c brs md id p.(psort) si sI
      components.(case_args_form) components.(case_context_form) components.(case_return_form)
      components.(case_branches_form) nc nI (tInd ind u args) nTc declared relevance constraints neutral
      components.(case_args_derivation) components.(case_context_derivation) components.(case_return_derivation)
      components.(case_branches_derivation) hI ltac:(constructor) sorts hscr (lift_computed_type Γ _ nTc si hType) types).
  - destruct id.(ind_ctors) as [|cd cds] eqn:constructors.
    + destruct brs; [|exact None].
      destruct (normalize_case_components rec Γ ci md id p []) as [components|]; [|exact None].
      pose (I := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))).
      destruct (rec (task_type Γ I sSProp)) as [[nI hI]|]; [|exact None].
      destruct (rec (task_term Γ c I nI sSProp hI)) as [[nc hc]|]; [|exact None].
      refine (finish_neutral rec Γ _
        (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort) (normal_instance p.(puinst))
          components.(case_args_form) components.(case_context_form) components.(case_return_form) nfNil nc nfNil)
        (case_result_type ci md id p p.(pindices) c) p.(psort) _).
      exact (dn_neutral_case_empty Σ Γ ci p c md id p.(psort)
        components.(case_args_form) components.(case_context_form) components.(case_return_form) nc nI
        declared constructors relevance constraints components.(case_args_derivation)
        components.(case_context_derivation) components.(case_return_derivation) hc).
    + destruct (checked_irrelevant_case Γ ci p c brs md id declared constraints relevance) as [data|]; [|exact None].
      exact (normalize_irrelevant_case_neutral rec Γ ci p c brs data).
Defined.

Definition normalize_neutral (rec : normalization_worker) Γ t (hint : sort) :
    option (normalization_output (task_neutral Γ t hint)).
Proof.
  destruct (isFixApp t) eqn:isfix.
  - exact (normalize_fix_neutral rec Γ t hint).
  - refine (match t as t0 return option (computed_neutral Γ t0) with
      | tRel i => _
      | tConst c u => _
      | tApp na sa sb A B f a => normalize_application_neutral rec Γ na sa sb A B f a
      | tProj p u params s c => normalize_projection_neutral rec Γ p u params s c
      | tCase ci p c brs => normalize_case_neutral rec Γ ci p c brs
      | _ => None end).
    + destruct (nth_error Γ i) as [decl|] eqn:lookup; [|exact None].
      destruct decl.(decl_body) as [body|] eqn:assumption; [exact None|].
      assert (neutral : whne Σ Γ (tRel i)).
      { apply dn_whne_rel. rw lookup. exact (f_equal Some assumption). }
      pose (A := lift0 (S i) decl.(decl_type)).
      destruct (rec (task_type Γ A decl.(decl_sort))) as [[nA hA]|]; [|exact None].
      exact (Some (expose_neutral Γ _ (nfRel i) A decl.(decl_sort) nA
        (dn_neutral_rel Σ Γ i decl decl.(decl_sort) nA lookup
          (normal_sort_eqb_refl Σ decl.(decl_sort)) neutral hA) hA)).
    + destruct (lookup_constant Σ c) as [decl|] eqn:lookup; [|exact None].
      destruct decl.(cst_body) as [body|] eqn:opaque; [exact None|].
      assert (declared : declared_constant Σ c decl).
      { apply declared_constant_from_gen. now apply lookup_constant_declared_gen. }
      destruct (instance_dec (Σ := Σ) decl.(cst_universes) u) as [instance|bad]; [|exact None].
      destruct (rec (task_type Γ decl.(cst_type)@[u] hint)) as [[nA hA]|]; [|exact None].
      exact (Some (expose_neutral Γ _ (nfConst c (normal_instance u)) decl.(cst_type)@[u] hint nA
        (dn_neutral_const Σ Γ c u decl hint nA declared instance
          (dn_whne_const Σ Γ c u decl declared opaque) hA) hA)).
Defined.

Definition non_eta_type A : option
    ((match A return Prop with tProd _ _ _ _ _ => False | _ => True end) *
     (forall i u args md id, A = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false)).
Proof.
  destruct A; try solve [refine (Some (I, _)); intros; discriminate].
  - exact None.
  - destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
    assert (declared : declared_inductive Σ ind md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    refine (when_verified (negb (eta_record id)) _). intro noteta. apply negb_true_iff in noteta.
    refine (Some (I, _)). intros i' u' args' md' id' same declared'.
    injection same as name instances arguments. subst i'.
    destruct wfΣ as [wfΣ'].
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ') declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ') declared')) as [em ei].
    subst md' id'. exact noteta.
Defined.

Definition normalize_term_neutral (rec : normalization_worker) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) : option ({n & deep_normal_whnf Σ Γ t n A nA s}).
Proof.
  destruct (non_eta_type A) as [[nonprod nonrecord]|]; [|exact None].
  destruct (rec (task_neutral Γ t s)) as [[n A' s' nA' hn hA']|]; [|exact None].
  refine (when_verified (normal_sort_eqb Σ s s') _). intro sorts.
  refine (when_verified (normal_form_eqb Σ nA nA') _). intro types.
  exact (Some (existT _ n (dn_normal_neutral Σ Γ t A n nA s A' nA' s'
    sorts hA nonprod nonrecord hn (lift_computed_type Γ A' nA' s' hA') types))).
Defined.

Definition normalize_term_sort (rec : normalization_worker) Γ t S U
    (hType : deep_type_whnf Σ Γ (tSort S) (nfSort S) U) :
    option ({n & deep_normal_whnf Σ Γ t n (tSort S) (nfSort S) U}).
Proof.
  refine (match t as t0 return option ({n & deep_normal_whnf Σ Γ t0 n (tSort S) (nfSort S) U}) with
    | tSort r => _
    | tProd na sa sb A B => _
    | tInd ind u args => _
    | t0 => normalize_term_neutral rec Γ t0 (tSort S) (nfSort S) U hType end).
  - destruct (decide_reflected (wf_sort_reflect Σ (s := r))) as [hr|bad]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ S (Sort.super r)) _). intro sorts.
    exact (Some (existT _ (nfSort r) (dn_normal_sort Σ Γ r S U hr hType sorts))).
  - destruct (Classes.eq_dec (relevance_of_sort sa) na.(binder_relevance)) as [rel|bad]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ S (Sort.sort_of_product sa sb)) _). intro sorts.
    destruct (rec (task_type Γ A sa)) as [[nA hA]|]; [|exact None].
    destruct (rec (task_type (Γ ,, vass na sa A) B sb)) as [[nB hB]|]; [|exact None].
    exact (Some (existT _ (nfProd na.(binder_relevance) sa sb nA nB)
      (dn_normal_prod Σ Γ na sa sb A B S U nA nB rel hType sorts hA hB))).
  - destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
    assert (declared : declared_inductive Σ ind md id).
    { apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
    destruct (instance_dec (Σ := Σ) md.(ind_universes) u) as [instance|bad]; [|exact None].
    refine (when_verified (normal_sort_eqb Σ S id.(ind_sort)@[u]) _). intro sorts.
    destruct (rec (task_args Γ args (List.rev (ind_telescope md id u)))) as [[nargs hargs]|]; [|exact None].
    exact (Some (existT _ (nfInd ind (normal_instance u) nargs)
      (dn_normal_ind Σ Γ ind u args md id S U nargs declared instance hType sorts hargs))).
Defined.

Definition normalize_term_function (rec : normalization_worker) Γ f na sa sb A B S nA nB
    (normal : whnf Σ Γ f) (sorted : wf_sort Σ S) (rel : isSortRel sa na.(binder_relevance))
    (sorts : normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true)
    (hA : deep_type Σ Γ A nA sa) (hB : deep_type Σ (Γ ,, vass na sa A) B nB sb) :
    option ({n & deep_normal_whnf Σ Γ f n (tProd na sa sb A B)
      (nfProd na.(binder_relevance) sa sb nA nB) S}).
Proof.
  destruct (rec (task_term (Γ ,, vass na sa A)
    (tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) B nB sb hB)) as [[nf body]|]; [|exact None].
  exact (Some (existT _ (nfLambda na.(binder_relevance) sa sb nA nB nf)
    (dn_normal_fun Σ Γ na sa sb f A B S nA nB nf normal sorted rel sorts hA hB body))).
Defined.

Definition normalize_term_cofix (rec : normalization_worker) Γ ds idx args i u params md id nI s
    (declared : declared_inductive Σ i md id) (noteta : eta_record id = false)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s) :
    option ({n & deep_normal_whnf Σ Γ (mkApps (tCoFix ds idx) args) n (tInd i u params) nI s}).
Proof.
  destruct (nth_error ds idx) as [decl|] eqn:selected; [|exact None].
  destruct (guards CoFix Γ ds) as [guarded|bad]; [|exact None].
  refine (when_verified (wf_cofixpoint Σ ds) _). intro wellformed.
  destruct (rec (task_mfix Γ (fix_context ds) ds)) as [[nds hds]|]; [|exact None].
  destruct (rec (task_spine Γ (tCoFix ds idx) decl.(dtype) args s)) as [[nargs [T spine]]|]; [|exact None].
  destruct (rec (task_type Γ T s)) as [[nT hT]|]; [|exact None].
  refine (when_verified (normal_form_eqb Σ nI nT) _). intro types.
  exact (Some (existT _ (nfCoFix idx nds nargs)
    (dn_normal_cofix Σ Γ ds idx decl args i u params md id nds nargs T nI s nT s
      selected declared noteta guarded wellformed hI hds spine hT types (normal_sort_eqb_refl Σ s)))).
Defined.

Definition normalize_term_ind_other (rec : normalization_worker) Γ t i u params md id nI s
    (declared : declared_inductive Σ i md id) (noteta : eta_record id = false)
    (hI : deep_type_whnf Σ Γ (tInd i u params) nI s) :
    option ({n & deep_normal_whnf Σ Γ t n (tInd i u params) nI s}).
Proof.
  pose proof (computational_decomposition t) as decomposition.
  destruct (decompose_app t) as [h args]. cbn in decomposition. rw decomposition.
  exact (match h as h0 return option ({n & deep_normal_whnf Σ Γ (mkApps h0 args) n (tInd i u params) nI s}) with
    | tCoFix ds idx => normalize_term_cofix rec Γ ds idx args i u params md id nI s declared noteta hI
    | h0 => normalize_term_neutral rec Γ (mkApps h0 args) (tInd i u params) nI s hI end).
Defined.

Definition normalize_term_ind (rec : normalization_worker) Γ t i u params md id nI s
    (declared : declared_inductive Σ i md id) (hI : deep_type_whnf Σ Γ (tInd i u params) nI s)
    (normal : whnf Σ Γ t) : option ({n & deep_normal_whnf Σ Γ t n (tInd i u params) nI s}).
Proof.
  destruct (eta_record id) eqn:eta.
  - destruct (lookup_constructor Σ i 0) as [[[md' id'] cd]|] eqn:lookup; [|exact None].
    assert (constructor : declared_constructor Σ (i, 0) md' id' cd).
    { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
    assert (eta' : eta_record id' = true).
    { destruct wfΣ as [wfΣ'].
      destruct (declared_inductive_inj
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ') declared)
        (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ') (proj1 constructor))) as [em ei].
      now rw ei. }
    destruct (rec (task_args Γ (params ++ record_projections i md' id' u params t)
      (List.rev (cstr_telescope i md' cd u)))) as [[nargs hargs]|]; [|exact None].
    exact (Some (existT _ (nfConstruct i 0 (normal_instance u) nargs)
      (dn_normal_record Σ Γ t i md' id' cd u params nI s nargs constructor normal eta' hI hargs))).
  - refine (match t as t0 return option ({n & deep_normal_whnf Σ Γ t0 n (tInd i u params) nI s}) with
      | tConstruct j k v args => _
      | t0 => normalize_term_ind_other rec Γ t0 i u params md id nI s declared eta hI end).
    destruct (computable_eq_dec j i) as [same|bad]; [|exact None].
    destruct (lookup_constructor Σ j k) as [[[md' id'] cd]|] eqn:lookup; [|exact None].
    assert (constructor : declared_constructor Σ (j, k) md' id' cd).
    { apply declared_constructor_from_gen. now apply lookup_constructor_declared_gen. }
    destruct (instance_dec (Σ := Σ) md'.(ind_universes) v) as [instance|bad]; [|exact None].
    refine (when_verified (negb (eta_record id')) _). intro noteta. apply negb_true_iff in noteta.
    destruct (rec (task_args Γ args (List.rev (cstr_telescope j md' cd v)))) as [[nargs hargs]|]; [|exact None].
    destruct (rec (task_type Γ (cstr_node_type j md' cd v args) s)) as [[nT hT]|]; [|exact None].
    refine (when_verified (normal_form_eqb Σ nI nT) _). intro types.
    refine (Some (existT _ (nfConstruct j k (normal_instance v) nargs) _)).
    subst i. exact (dn_normal_construct Σ Γ j k v args md' id' cd u params nI s nargs nT s
      constructor instance noteta hI hargs hT types (normal_sort_eqb_refl Σ s)).
Defined.

Definition term_head_statement j : Type :=
  match j with
  | nj_type_whnf Γ A nA s => forall t, whnf Σ Γ t -> option ({n & deep_normal_whnf Σ Γ t n A nA s})
  | _ => unit
  end.

Definition normalize_term_head_certificate (rec : normalization_worker) j (h : normal_derivation Σ j) :
    term_head_statement j :=
  match h in normal_derivation _ j0 return term_head_statement j0 with
  | dn_type_sort Γ r sr hr hS equal => fun t normal =>
      normalize_term_sort rec Γ t r sr (dn_type_sort Σ Γ r sr hr hS equal)
  | dn_type_prod Γ na sa sb A B sr nA nB sorted rel sorts hA hB => fun t normal =>
      normalize_term_function rec Γ t na sa sb A B sr nA nB normal sorted rel sorts hA hB
  | dn_type_ind Γ i u params md id s nargs declared instance sorted sorts hargs => fun t normal =>
      normalize_term_ind rec Γ t i u params md id (nfInd i (normal_instance u) nargs) s declared
        (dn_type_ind Σ Γ i u params md id s nargs declared instance sorted sorts hargs) normal
  | dn_type_neutral Γ A nA s s' sr sorted sorts neutral hA equal => fun t normal =>
      normalize_term_neutral rec Γ t A nA s (dn_type_neutral Σ Γ A nA s s' sr sorted sorts neutral hA equal)
  | _ => tt
  end.

Definition normalize_term_head (rec : normalization_worker) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (normal : whnf Σ Γ t) :
    option ({n & deep_normal_whnf Σ Γ t n A nA s}) :=
  normalize_term_head_certificate rec _ hA t normal.

Definition normalize_nonproof_term (rec : normalization_worker) Γ t A nA s
    (hA : deep_type Σ Γ A nA s) (nonproof : Sort.is_sprop s = false) :
    option ({n & deep_normal Σ Γ t n A nA s}).
Proof.
  destruct (type_head Γ A nA s hA) as [A' [typeRed typeNormal]].
  destruct (rec (task_head Γ t)) as [head|]; [|exact None].
  destruct (normalize_term_head rec Γ head.(head_term) A' nA s typeNormal head.(head_normal))
    as [[n termNormal]|]; [|exact None].
  exact (Some (existT _ n (dn_normal_red Σ Γ t head.(head_term) A A' n nA s typeRed
    (dn_red_term Σ Γ t head.(head_term) A' s head.(head_reduction) head.(head_normal)) termNormal nonproof))).
Defined.

Definition normalize_term (rec : normalization_worker) Γ t A nA s
    (hA : deep_type Σ Γ A nA s) : option (normalization_output (task_term Γ t A nA s hA)).
Proof.
  destruct s as [| |u].
  - exact (Some (existT _ (nfProof nA) (dn_normal_proof Σ Γ t A nA hA))).
  - exact (normalize_nonproof_term rec Γ t A nA sProp hA eq_refl).
  - exact (normalize_nonproof_term rec Γ t A nA (sType u) hA eq_refl).
Defined.

Definition normalization_step (rec : normalization_worker) : normalization_worker :=
  fun q => match q as q0 return option (normalization_output q0) with
  | task_head Γ t => normalize_head rec Γ t
  | task_type Γ A s => normalize_type rec Γ A s
  | task_term Γ t A nA s hA => normalize_term rec Γ t A nA s hA
  | task_neutral Γ t hint => normalize_neutral rec Γ t hint
  | task_args Γ args Δ => normalize_arguments rec Γ args Δ
  | task_spine Γ h T args hint => normalize_spine rec Γ h T args hint
  | task_context Γ Δ => normalize_context rec Γ Δ
  | task_mfix Γ Ξ ds => normalize_mfix rec Γ Ξ ds
  | task_branches Γ ci md id p k ctors brs => normalize_branches rec Γ ci md id p k ctors brs
  end.

Fixpoint run_normalization (fuel : nat) : normalization_worker :=
  match fuel with
  | 0 => fun _ => None
  | S remaining => normalization_step (run_normalization remaining)
  end.

(** This entry point computes both forms from syntax.  Exhausted fuel or a
    failed constraint returns [None], which does not imply untypability. *)
Definition normalize_with_fuel fuel Γ t A s : option (normalization_result (Σ := Σ) Γ t A s) :=
  match run_normalization fuel (task_type Γ A s) with
  | None => None
  | Some (existT nA hA) =>
      match run_normalization fuel (task_term Γ t A nA s hA) with
      | None => None
      | Some (existT n hn) => Some {| normalized_term := n; normalized_type := nA;
          normalization_derivation := hn |}
      end
  end.

(** Totality needs a bound for each well-typed input.  The bound supplies no
    normal form: the syntax evaluator computes and certifies the result. *)
Definition normalization_termination : Type :=
  forall Γ t A s, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
    {fuel : nat & normalize_with_fuel fuel Γ t A s <> None}.

(** A [normalization_function] can no longer be built from this bound, and
    that is the point: its typing arguments are propositions, so no fuel can
    be read out of them.  [PCUICPartialNormalization] searches for the fuel
    instead, and uses the bound only to prove that the search is defined,
    which is a proposition.  The bound itself is still what justifies
    totality, and [PCUICNormalizationTypedValidity] still produces it. *)

End SyntaxNormalization.

Arguments head_term {cf gc Σ Γ t} _.
Arguments head_reduction {cf gc Σ Γ t} _.
Arguments head_normal {cf gc Σ Γ t} _.
Arguments head_source_neutral {cf gc Σ Γ t} _.
Arguments neutral_form {cf gc Σ Γ t} _.
Arguments neutral_type {cf gc Σ Γ t} _.
Arguments neutral_sort {cf gc Σ Γ t} _.
Arguments neutral_type_form {cf gc Σ Γ t} _.
Arguments neutral_derivation {cf gc Σ Γ t} _.
Arguments neutral_type_derivation {cf gc Σ Γ t} _.
Arguments case_args_form {cf gc Σ Γ ci md id p brs} _.
Arguments case_context_form {cf gc Σ Γ ci md id p brs} _.
Arguments case_return_form {cf gc Σ Γ ci md id p brs} _.
Arguments case_branches_form {cf gc Σ Γ ci md id p brs} _.
Arguments case_args_derivation {cf gc Σ Γ ci md id p brs} _.
Arguments case_context_derivation {cf gc Σ Γ ci md id p brs} _.
Arguments case_return_derivation {cf gc Σ Γ ci md id p brs} _.
Arguments case_branches_derivation {cf gc Σ Γ ci md id p brs} _.

Section SyntaxConversion.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

(** An inconclusive normalization returns [None]; only a completed comparison
    can return a certified rejection. The type sort is supplied by the caller. *)
Definition isconv_term_with_fuel fuel {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) :
    option (conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥)) :=
  match normalize_with_fuel wfΣ guards fuel Γ t A s,
        normalize_with_fuel wfΣ guards fuel Γ u A s with
  | Some nl, Some nr => Some (isconv_normalized wfΣ hInj hNorm hComparison
      (translate_typed_sq ht hA) (translate_typed_sq hu hA) nl nr)
  | _, _ => None
  end.

Theorem isconv_term_with_fuel_sound fuel {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) result :
  isconv_term_with_fuel fuel ht hu hA = Some result ->
  conversion_answer result = true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. intros _. apply conversion_result_sound. Qed.

Theorem isconv_term_with_fuel_rejects fuel {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hA : ∥ typing Σ Γ A (tSort s) ∥) result :
  isconv_term_with_fuel fuel ht hu hA = Some result ->
  conversion_answer result = false ->
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False.
Proof. intros _. apply conversion_result_rejects. Qed.

End SyntaxConversion.
