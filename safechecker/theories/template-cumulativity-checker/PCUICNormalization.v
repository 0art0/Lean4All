(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICIndProjCheck.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Shared normalization certificate types and constructors.

    The bounded evaluator is retired. These helpers compose computational
    reductions and unpack certificates used by direct conversion proofs. *)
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
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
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
  neutral_type_derivation : deep_type_whnf Σ Γ neutral_type neutral_type_form neutral_sort;
  neutral_type_head : whnf Σ Γ neutral_type
}.
Arguments neutral_form {Γ t} _.
Arguments neutral_type {Γ t} _.
Arguments neutral_sort {Γ t} _.
Arguments neutral_type_form {Γ t} _.
Arguments neutral_derivation {Γ t} _.
Arguments neutral_type_derivation {Γ t} _.
Arguments neutral_type_head {Γ t} _.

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
    neutral_type_form := nA; neutral_type_derivation := normal;
    neutral_type_head := ltac:(clear -red; unfold deep_red_type in red; depelim red; assumption) |}.
  exact (dn_neutral_red Σ Γ t A A' s n h red).
Defined.

Definition type_sort_statement j : Type :=
  match j with
  | nj_type Γ A nA s | nj_type_whnf Γ A nA s => wf_sort Σ s
  | _ => unit
  end.

Lemma computed_type_sort_wf j (h : normal_derivation Σ j) : type_sort_statement j.
Proof. induction h; cbn [type_sort_statement] in *; try exact tt; assumption. Defined.

(** A type certificate in weak-head form is read as a type certificate once
    its weak-head normality is known.  The certificate alone does not give it:
    [dn_type_up] admits a lift over a product, which still reduces. *)
Definition lift_computed_type Γ A nA s (h : deep_type_whnf Σ Γ A nA s) (wh : whnf Σ Γ A) :
    deep_type Σ Γ A nA s :=
  dn_type_red Σ Γ A A nA s (dn_red_type Σ Γ A A s (dn_red_refl Σ Γ A) wh) h.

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
    (lift_computed_type Γ _ nTf S hT (dn_whnf_prod Σ Γ na' sa' sb' A' B')) hA hB types harg harg').
Defined.

Definition non_eta_type A : option
    ((match A return Prop with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) *
     (forall i u args md id, A = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false)).
Proof.
  destruct A; try solve [refine (Some (I, _)); intros; discriminate].
  all: try (cbn beta iota; match goal with |- option (False * _) => exact None end).
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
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
  destruct (rec (task_neutral Γ t s)) as [[n A' s' nA' hn hA' whA']|]; [|exact None].
  destruct (Classes.eq_dec (relevance_of_sort s) (relevance_of_sort s')) as [sorts|]; [|exact None].
  refine (when_verified (normal_type_el_eqb Σ s nA s' nA') _). intro types.
  exact (Some (existT _ n (dn_normal_neutral Σ Γ t A n nA s A' nA' s'
    sorts hA nonprod nonrecord hn (lift_computed_type Γ A' nA' s' hA' whA') types))).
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
    destruct (ind_var ind md id) as [v|] eqn:var.
    + exact (Some (existT _ _
        (dn_normal_indV Σ Γ ind u args md id v S U nargs declared var instance hType sorts hargs))).
    + exact (Some (existT _ (nfInd ind (normal_instance u) nargs)
        (dn_normal_ind Σ Γ ind u args md id S U nargs declared var instance hType sorts hargs))).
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
  refine (when_verified (normal_type_el_eqb Σ s nI s nT) _). intro types.
  exact (Some (existT _ (nfCoFix idx nds nargs)
    (dn_normal_cofix Σ Γ ds idx decl args i u params md id nds nargs T nI s nT s
      selected declared noteta guarded wellformed hI hds spine hT types eq_refl))).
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
    destruct (ind_var j md' id') as [vr|] eqn:var.
    + (* A cumulative block: the computed node type stands at its own sort and
         is compared with the stored one up to lifts (TO_REVIEW note 132). *)
      destruct (rec (task_type Γ (cstr_node_type j md' cd v args) id'.(ind_sort)@[v])) as [[nT hT]|]; [|exact None].
      refine (when_verified (normal_type_el_eqb Σ s nI id'.(ind_sort)@[v] nT) _). intro types.
      refine (Some (existT _ _ _)).
      subst i. exact (dn_normal_constructV Σ Γ j k v args md' id' cd vr u params nI s nargs nT _
        constructor instance noteta var hI hargs hT types).
    + destruct (rec (task_type Γ (cstr_node_type j md' cd v args) s)) as [[nT hT]|]; [|exact None].
      refine (when_verified (normal_form_eqb Σ nI nT) _). intro types.
      refine (Some (existT _ (nfConstruct j k (normal_instance v) nargs) _)).
      subst i. exact (dn_normal_construct Σ Γ j k v args md' id' cd u params nI s nargs nT s
        constructor instance noteta var hI hargs hT types (normal_sort_eqb_refl Σ s)).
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
  | dn_type_ind Γ i u params md id s nargs declared var instance sorted sorts hargs => fun t normal =>
      normalize_term_ind rec Γ t i u params md id (nfInd i (normal_instance u) nargs) s declared
        (dn_type_ind Σ Γ i u params md id s nargs declared var instance sorted sorts hargs) normal
  | dn_type_indV Γ i u params md id v s nargs declared var instance sorted sorts hargs => fun t normal =>
      normalize_term_ind rec Γ t i u params md id _ s declared
        (dn_type_indV Σ Γ i u params md id v s nargs declared var instance sorted sorts hargs) normal
  | dn_type_neutral Γ A nA s A' nA' Sa sorted hA' neutral hA equal => fun t normal =>
      normalize_term_neutral rec Γ t A nA s (dn_type_neutral Σ Γ A nA s A' nA' Sa sorted hA' neutral hA equal)
  (* TODO(lift completeness): a term at a stuck lift is not normalized yet. *)
  | dn_type_up _ _ _ _ _ _ _ _ _ _ _ _ => fun _ _ => None
  | _ => tt
  end.

Definition normalize_term_head (rec : normalization_worker) Γ t A nA s
    (hA : deep_type_whnf Σ Γ A nA s) (normal : whnf Σ Γ t) :
    option ({n & deep_normal_whnf Σ Γ t n A nA s}) :=
  normalize_term_head_certificate rec _ hA t normal.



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
Arguments neutral_type_head {cf gc Σ Γ t} _.
