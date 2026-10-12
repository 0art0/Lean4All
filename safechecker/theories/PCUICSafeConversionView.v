(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Conversion by a view and shallow reduction

    Reflexivity and SProp proof irrelevance conclude immediately. Otherwise
    the view exposes a computational head step on either side. The shallow
    budget bounds this optimization; exhausting it invokes the complete deep
    checker and never reports non-conversion by itself. *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect
  PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICClosedTyp
  PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
  PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export PCUICSafeConversion.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Views.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Computational evidence for a shallow step, with the residual condition
    used by the existing reduction soundness theorem. No typing is stored. *)
Record shallow_step (Γ : context) (t u : term) : Type := {
  shallow_derivation : normal_derivation Σ (nj_step Γ t u);
  shallow_elementary : ComputationalSoundness.elementary_reduction shallow_derivation
}.
Arguments shallow_derivation {Γ t u} _.
Arguments shallow_elementary {Γ t u} _.

Definition shallow_beta Γ na sA sB A B na' sA' sB' A' B' b a :
    shallow_step Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a}) :=
  {| shallow_derivation := dn_beta Σ Γ na sA sB A B na' sA' sB' A' B' b a;
     shallow_elementary := tt |}.

Definition shallow_zeta Γ na sB b B t T :
    shallow_step Γ (tLetIn na sB b B t T) (t{0 := b}) :=
  {| shallow_derivation := dn_zeta Σ Γ na sB b B t T;
     shallow_elementary := tt |}.

Definition direct_head_step Γ (t : term) : option ({ u : term & shallow_step Γ t u }).
Proof.
  refine (match t as t0 return option ({ u : term & shallow_step Γ t0 u }) with
  | tRel i => _
  | tLetIn na sB b B body T => Some (existT _ _ (shallow_zeta Γ na sB b B body T))
  | tApp na sA sB A B f a => _
  | tConst c inst => _
  | _ => None
  end).
  - destruct (nth_error Γ i) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [na [body|] A sd]; [|exact None].
    refine (Some (existT _ (lift0 (S i) body) _)).
    unshelve refine {| shallow_derivation := dn_rel Σ Γ i body _;
      shallow_elementary := tt |}.
    rewrite lookup. reflexivity.
  - exact (match f as f0 return option ({ u : term & shallow_step Γ (tApp na sA sB A B f0 a) u }) with
    | tLambda na' sa sb A' B' b =>
      Some (existT _ _ (shallow_beta Γ na sA sB A B na' sa sb A' B' b a))
    | _ => None end).
  - destruct (lookup_env Σ c) as [decl|] eqn:lookup; [|exact None].
    destruct decl as [decl|decl]; [|exact None].
    destruct decl.(cst_body) as [body|] eqn:body_eq; [|exact None].
    refine (Some (existT _ (body@[inst]) _)).
    unshelve refine {| shallow_derivation := dn_delta Σ Γ c decl body inst _ body_eq;
      shallow_elementary := tt |}.
    apply declared_constant_from_gen. exact lookup.
Defined.

Definition shallow_app Γ na sA sB A B f f' a (h : shallow_step Γ f f') :
    shallow_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a) :=
  {| shallow_derivation := dn_step_app Σ Γ na sA sB A B f f' a h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

Definition shallow_proj Γ p inst pars s c c' (h : shallow_step Γ c c') :
    shallow_step Γ (tProj p inst pars s c) (tProj p inst pars s c') :=
  {| shallow_derivation := dn_step_proj Σ Γ p inst pars s c c' h.(shallow_derivation);
     shallow_elementary := h.(shallow_elementary) |}.

(** Search the head spine only, preserving domains, codomains, arguments and
    binder bodies. Applications of transparent constants can expose beta. *)
Fixpoint shallow_head_step Γ (t : term) {struct t} :
    option ({ u : term & shallow_step Γ t u }) :=
  match direct_head_step Γ t with
  | Some result => Some result
  | None =>
    match t as t0 return option ({ u : term & shallow_step Γ t0 u }) with
    | tApp na sA sB A B f a =>
      match shallow_head_step Γ f with
      | Some (existT f' h) =>
        Some (existT _ _ (shallow_app Γ na sA sB A B f f' a h))
      | None => None end
    | tProj p inst pars s c =>
      match shallow_head_step Γ c with
      | Some (existT c' h) => Some (existT _ _ (shallow_proj Γ p inst pars s c c' h))
      | None => None end
    | _ => None end
  end.

Inductive conversion_view (Γ : context) (A t u : term) : Type :=
| ViewReflexive : t = u -> conversion_view Γ A t u
| ViewProof : ∥ is_irrelevant typing Σ Γ A ∥ -> conversion_view Γ A t u
| ViewReduceLeft : forall t', shallow_step Γ t t' -> conversion_view Γ A t u
| ViewReduceRight : forall u', shallow_step Γ u u' -> conversion_view Γ A t u
(** Projection of a constructor, which the shallow step relation cannot carry:
    its specification premise is the projected argument's typing, a [Type] that
    the squashed [wf Σ] cannot yield and that the step record would have to
    store. The view stores the decidable syntax instead, and the loop builds
    the certificate under the squash. Only a redex at the TOP of a side is
    recognized, since a redex under a spine would need the step record. *)
| ViewProjLeft : forall p inst pars s ind inst' args arg,
    t = tProj p inst pars s (tConstruct ind 0 inst' args) ->
    ind = p.(proj_ind) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true ->
    conversion_view Γ A t u
| ViewProjRight : forall p inst pars s ind inst' args arg,
    u = tProj p inst pars s (tConstruct ind 0 inst' args) ->
    ind = p.(proj_ind) ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    normal_form_eqb Σ (normal_instance inst) (normal_instance inst') = true ->
    conversion_view Γ A t u
| ViewSort : forall sl sr, t = tSort sl -> u = tSort sr -> conversion_view Γ A t u
(** At a product type a pair converts as soon as its applications to a fresh
    variable do.  No condition on the two sides: two lambdas expand and then
    beta reduce, which is the abstraction congruence for free. *)
| ViewEta : forall na sA sB dom cod, A = tProd na sA sB dom cod ->
    conversion_view Γ A t u
(** Two stuck applications descend into their four components.  The stored
    annotations are compared, which is what the typed congruence needs, and
    the decidable parts of that comparison are settled here. *)
| ViewApp : forall na sA sB dom cod f a na' sA' sB' dom' cod' f' a',
    t = tApp na sA sB dom cod f a -> u = tApp na' sA' sB' dom' cod' f' a' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB -> wf_sort Σ sB' ->
    conversion_view Γ A t u
(** Two products descend into domain and codomain.  This is the pair a
    checker meets most often, since comparing a function's domain against its
    argument's type is a conversion between two types. *)
| ViewProd : forall na sA sB dom cod na' sA' sB' dom' cod',
    t = tProd na sA sB dom cod -> u = tProd na' sA' sB' dom' cod' ->
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB -> wf_sort Σ sB' ->
    conversion_view Γ A t u
(** At a record type a pair descends into its FIELDS: the rule compares the two
    eta expansions, which are constructor nodes built from each side's own
    projections. Keyed on the inductive being a record and not on a projection
    existing, so a record with no fields is covered. *)
| ViewRecord : forall ind inst args md id cd,
    A = tInd ind inst args ->
    declared_constructor Σ (ind, 0) md id cd ->
    eta_record id = true ->
    conversion_view Γ A t u
| ViewDeep : conversion_view Γ A t u.
Arguments ViewReflexive {Γ A t u} _.
Arguments ViewProof {Γ A t u} _.
Arguments ViewReduceLeft {Γ A t u} _ _.
Arguments ViewReduceRight {Γ A t u} _ _.
Arguments ViewProjLeft {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {Γ A t u} _ _ _ _.
Arguments ViewEta {Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewDeep {Γ A t u}.

Definition shape_view Γ A t u : conversion_view Γ A t u :=
  match t as t0 return conversion_view Γ A t0 u with
  | tSort sl => match u as u0 return conversion_view Γ A (tSort sl) u0 with
    | tSort sr => ViewSort sl sr eq_refl eq_refl
    | _ => ViewDeep end
  | _ => ViewDeep end.

(** The decidable part of comparing two binder-carrying nodes' annotations,
    which [tApp] and [tProd] store in the same shape: the binder annotation,
    the two sort comparisons, and the well formedness of all four sorts. An
    equal sort may still mention a level the environment does not declare, so
    both sides are checked; the unprimed halves are what lets a recursive call
    sort [tSort sA] on its own. *)
Definition binder_sorts_agree (na : aname) (sA sB : sort)
    (na' : aname) (sA' sB' : sort) :
    option (eq_binder_annot na na' × compare_sort Σ Conv sA sA'
      × wf_sort Σ sA × wf_sort Σ sA'
      × compare_sort Σ Conv sB sB' × wf_sort Σ sB × wf_sort Σ sB').
Proof.
  destruct (eq_binder_annot_dec na na') as [annots|]; [|exact None].
  destruct (normal_sort_eqb Σ sA sA') eqn:sortsA; [|exact None].
  destruct (normal_sort_eqb Σ sB sB') eqn:sortsB; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA) as [wsA|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sA') as [wsA'|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB) as [wsB|]; [|exact None].
  destruct (wf_sort_dec (Σ := Σ) sB') as [wsB'|]; [|exact None].
  apply Some. repeat split; try eassumption.
  - now apply normal_sort_eqb_spec.
  - now apply normal_sort_eqb_spec.
Defined.

(** Two applications descend only if the decidable part of the annotation
    comparison holds: the binder annotations, the two sort comparisons, and
    the well formedness of the four sorts.  A sort an equal sort mentions may
    still be undeclared, which is why both sides are checked. *)
Definition congruence_app Γ A na sA sB dom cod f a na' sA' sB' dom' cod' f' a' :
    conversion_view Γ A
      (tApp na sA sB dom cod f a) (tApp na' sA' sB' dom' cod' f' a') :=
  match binder_sorts_agree na sA sB na' sA' sB' with
  | Some (annots, (sortsA, (wsA, (wsA', (sortsB, (wsB, wsB')))))) =>
      ViewApp na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
        eq_refl eq_refl annots sortsA wsA wsA' sortsB wsB wsB'
  | None => ViewDeep
  end.

Definition congruence_prod Γ A na sA sB dom cod na' sA' sB' dom' cod' :
    conversion_view Γ A (tProd na sA sB dom cod) (tProd na' sA' sB' dom' cod') :=
  match binder_sorts_agree na sA sB na' sA' sB' with
  | Some (annots, (sortsA, (wsA, (wsA', (sortsB, (wsB, wsB')))))) =>
      ViewProd na sA sB dom cod na' sA' sB' dom' cod'
        eq_refl eq_refl annots sortsA wsA wsA' sortsB wsB wsB'
  | None => ViewDeep
  end.

Definition congruence_view Γ A t u : conversion_view Γ A t u :=
  match t as t0, u as u0 return conversion_view Γ A t0 u0 with
  | tApp na sA sB dom cod f a, tApp na' sA' sB' dom' cod' f' a' =>
      congruence_app Γ A na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
  | tProd na sA sB dom cod, tProd na' sA' sB' dom' cod' =>
      congruence_prod Γ A na sA sB dom cod na' sA' sB' dom' cod'
  | t0, u0 => shape_view Γ A t0 u0
  end.

(** Eta is tried at a product type before congruence, since a function's
    components are not the node's: the pair may be any two terms. *)
(** Eta is worth taking only against a constructor. Two STUCK record values
    convert exactly when their fields do, which is what the deep checker
    decides for the pair itself; expanding them instead would send one deep
    check per field where one for the pair would do. So the view asks for a
    constructor on a side, which is the case the expansion settles: the other
    side's projections meet the constructor's fields by iota. *)
Definition record_side (v : term) : bool :=
  match v with tConstruct _ _ _ _ => true | _ => false end.

(** A record type, looked up: the inductive must declare one constructor and
    carry the eta flag. Nothing else of the declaration is read here. *)
Definition record_view Γ ind inst args t u :
    conversion_view Γ (tInd ind inst args) t u.
Proof.
  destruct (record_side t || record_side u) eqn:expandable;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  destruct (eta_record id) eqn:record;
    [|exact (congruence_view Γ (tInd ind inst args) t u)].
  refine (ViewRecord ind inst args md id cd eq_refl _ record).
  split; [|exact ctor].
  apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen.
Defined.

Definition eta_view Γ A t u : conversion_view Γ A t u :=
  match A as A0 return conversion_view Γ A0 t u with
  | tProd na sA sB dom cod => ViewEta na sA sB dom cod eq_refl
  | tInd ind inst args => record_view Γ ind inst args t u
  | A0 => congruence_view Γ A0 t u
  end.

(** The projected field, when a side is a projection of a constructor of the
    projection's own inductive. Everything checked here is syntax, except the
    universe instances, which are compared modulo the ambient constraints as
    the reduction rule asks. *)
Definition proj_iota_left Γ A t u : option (conversion_view Γ A t u).
Proof.
  refine (match t as t0 return option (conversion_view Γ A t0 u) with
  | tProj p inst pars s (tConstruct ind k inst' args) => _
  | _ => None
  end).
  destruct (eq_dec ind p.(proj_ind)) as [same|]; [|exact None].
  destruct k as [|k]; [|exact None].
  destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:hnth;
    [|exact None].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:hinst; [|exact None].
  exact (Some (ViewProjLeft p inst pars s ind inst' args arg
    eq_refl same hnth hinst)).
Defined.

Definition proj_iota_right Γ A t u : option (conversion_view Γ A t u).
Proof.
  refine (match u as u0 return option (conversion_view Γ A t u0) with
  | tProj p inst pars s (tConstruct ind k inst' args) => _
  | _ => None
  end).
  destruct (eq_dec ind p.(proj_ind)) as [same|]; [|exact None].
  destruct k as [|k]; [|exact None].
  destruct (nth_error args (p.(proj_npars) + p.(proj_arg))) as [arg|] eqn:hnth;
    [|exact None].
  destruct (normal_form_eqb Σ (normal_instance inst) (normal_instance inst'))
    eqn:hinst; [|exact None].
  exact (Some (ViewProjRight p inst pars s ind inst' args arg
    eq_refl same hnth hinst)).
Defined.

(** Iota at a projection comes after the shallow steps and before eta, since
    it is a reduction: a redex is cheaper to reduce than to decompose. *)
Definition iota_view Γ A t u : conversion_view Γ A t u :=
  match proj_iota_left Γ A t u with
  | Some view => view
  | None => match proj_iota_right Γ A t u with
    | Some view => view
    | None => eta_view Γ A t u end
  end.

(** A head step first, as a kernel does: congruence is for terms that are
    stuck, and a redex is cheaper to reduce than to decompose. *)
Definition reduction_view Γ A t u : conversion_view Γ A t u :=
  match shallow_head_step Γ t with
  | Some (existT t' h) => ViewReduceLeft t' h
  | None => match shallow_head_step Γ u with
    | Some (existT u' h) => ViewReduceRight u' h
    | None => iota_view Γ A t u end
  end.

(** Equality is checked before inspecting the type or looking for reductions.
    Equality of the Template views alone does not justify this branch. *)
Definition conversion_viewc {Γ A s}
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) (t u : term) : conversion_view Γ A t u.
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ViewReflexive same).
  - destruct s.
    + apply ViewProof. sq. exists sSProp. exact (hAs, eq_refl).
    + exact (reduction_view Γ A t u).
    + exact (reduction_view Γ A t u).
Defined.

Definition reflexivity_conversion {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (same : t = u) :
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. subst u. sq. now apply cumul_Refl. Defined.

Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥).

(** The step itself stays computational: it is built from syntax and costs no
    assumption.  What it JUSTIFIES is a proposition, which is where the
    injectivity assumption is used and therefore erased. *)
Definition shallow_step_sound {Γ t u A} (h : shallow_step Γ t u)
    (ht : ∥ typing Σ Γ t A ∥) :
    ∥ typing Σ Γ u A * cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  sq.
  pose proof (ComputationalSoundness.normal_derivation_elementary_reduction_sound
    wfΣ hInj _ h.(shallow_derivation) h.(shallow_elementary) A ht) as hc.
  exact ((cumul_typing wfΣ _ _ _ _ _ hc).2, hc).
Defined.

(** Sorts compare directly under the universe constraints at the canonical
    right-hand type. A type transported by conversion uses the fallback. *)
Definition sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
    (canonical : A = tSort (Sort.super sr))
    (equal : normal_sort_eqb Σ sl sr = true) :
    ∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥.
Proof.
  subst A. sq. apply cumul_Sort.
  - exact (typing_wf_local ht).
  - exact (typing_sort_wf wfΣ ht).
  - exact (typing_sort_wf wfΣ hu).
  - apply normal_sort_eqb_spec in equal. exact equal.
Defined.

Definition check_sort_conversion {Γ sl sr A}
    (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥) :
    option (∥ cumulSpec0 typing Σ Γ Conv (tSort sl) (tSort sr) A ∥).
Proof.
  destruct (eq_dec A (tSort (Sort.super sr))) as [canonical|other]; [|exact None].
  destruct (normal_sort_eqb Σ sl sr) eqn:equal; [|exact None].
  exact (Some (sort_conversion ht hu canonical equal)).
Defined.

Context (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

(** Retain the caller's translated terms in error reports after head reduction. *)
Definition original_error t u (e : conversion_error) : conversion_error :=
  {| error_left := trans t; error_right := trans u;
     error_left_normal := e.(error_left_normal);
     error_right_normal := e.(error_right_normal) |}.

(** ** The fields of a record, compared one by one

    A plain fixpoint over the declared projections, taking the comparison as an
    argument rather than being mutually recursive with it, so the loop's own
    budget recursion is untouched.

    A field whose two instantiated types differ is not compared. That happens
    exactly when the field's type depends on the scrutinee, where the two sides'
    types are related by the EARLIER fields' conversions, which this walk does
    not carry; the node is then declined and the pair goes to the deep checker.
    For a record whose fields have independent types, and for the first field of
    any record, the two types are equal and nothing is lost. *)
Section RecordFields.
Context (Γ : context) (ind : inductive) (md : mutual_inductive_body)
  (id : one_inductive_body) (cd : constructor_body) (inst : Instance.t)
  (args : list term) (t u : term)
  (hd : declared_constructor Σ (ind, 0) md id cd)
  (heta : eta_record id = true)
  (ht : ∥ typing Σ Γ t (tInd ind inst args) ∥)
  (hu : ∥ typing Σ Γ u (tInd ind inst args) ∥).

Definition field_pair (k : nat) (pd : projection_body) : Type :=
  ComputationalSoundness.retypable_conv Σ Γ
    (tProj (mkProjection ind md.(ind_npars) k) inst args
      (subst_instance inst pd.(proj_sort)) t)
    (tProj (mkProjection ind md.(ind_npars) k) inst args
      (subst_instance inst pd.(proj_sort)) u).

Definition field_comparator : Type :=
  forall a b A s, ∥ typing Σ Γ a A ∥ -> ∥ typing Σ Γ b A ∥ ->
    ∥ typing Σ Γ A (tSort s) ∥ ->
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv a b A ∥).

Fixpoint record_field_walk (compare : field_comparator) (k : nat)
    (projs : list projection_body)
    (facts : forall j pd, nth_error projs j = Some pd ->
      nth_error id.(ind_projs) (k + j) = Some pd)
    {struct projs} : option (∥ Alli field_pair k projs ∥).
Proof.
  destruct projs as [|pd rest].
  - exact (Some (sq Alli_nil)).
  - pose proof (hnth := facts 0 pd eq_refl).
    rewrite Nat.add_0_r in hnth.
    destruct (eq_dec (subst0 (u :: List.rev args) pd.(proj_type)@[inst])
                     (subst0 (t :: List.rev args) pd.(proj_type)@[inst]))
      as [heq|]; [|exact None].
    destruct (compare _ _ _ _
      (record_field_typing wfΣ hd heta hnth ht)
      (record_field_typing_moved wfΣ hd heta hnth hu heq)
      (record_field_sorting wfΣ hd heta hnth ht)) as [conv|e no]; [|exact None].
    assert (facts' : forall j pd', nth_error rest j = Some pd' ->
      nth_error id.(ind_projs) (S k + j) = Some pd').
    { intros j pd' found. rewrite Nat.add_succ_comm.
      exact (facts (S j) pd' found). }
    destruct (record_field_walk compare (S k) rest facts') as [others|];
      [|exact None].
    refine (Some _).
    destruct (retypable_of_conversion wfΣ conv) as [c]. destruct others as [o].
    exact (sq (Alli_cons c o)).
Defined.
End RecordFields.

Fixpoint isconv_view_at (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) {struct budget} :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (conversion_viewc hAs t u) as
    [same|irrel|t' step|u' step
    |p inst pars ps ind inst' args arg left_eq family selected instances
    |p inst pars ps ind inst' args arg right_eq family selected instances
    |sl sr left_eq right_eq
    |na sA sB dom cod type_eq
    |na sA sB dom cod f a na' sA' sB' dom' cod' f' a'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |na sA sB dom cod na' sA' sB' dom' cod'
     left_eq right_eq annots sortsA wsA wsA' sortsB wsB wsB'
    |ind inst args md id cd type_eq declared record|].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - apply ConvSuccess. sq. apply cumul_PI; assumption.
  - destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + pose proof (hstep := shallow_step_sound step ht).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (map_squash fst hstep) hu hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact hstep.2|exact yes].
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hstep.1)
          | |exact conv].
        now apply cumul_Sym.
  - destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + pose proof (hstep := shallow_step_sound step hu).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        ht (map_squash fst hstep) hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|].
        now apply cumul_Sym.
      * refine (ConvError (original_error t u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact conv|exact hstep.2].
  - (* the projected field, on the left *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t.
      pose proof (hstep := proj_iota_reduct wfΣ hInj family selected instances ht).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (map_squash fst hstep) hu hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact hstep.2|exact yes].
      * refine (ConvError (original_error
          (tProj p inst pars ps (tConstruct ind 0 inst' args)) u e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) hstep.1)
          | |exact conv].
        now apply cumul_Sym.
  - (* the projected field, on the right *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst u.
      pose proof (hstep := proj_iota_reduct wfΣ hInj family selected instances hu).
      destruct (isconv_view_at budget normalize _ _ _ _ _
        ht (map_squash fst hstep) hAs) as [yes|e no].
      * apply ConvSuccess. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact yes|].
        now apply cumul_Sym.
      * refine (ConvError (original_error t
          (tProj p inst pars ps (tConstruct ind 0 inst' args)) e) _).
        intro conv. apply no. sq.
        eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) ht)
          |exact conv|exact hstep.2].
  - subst t u. destruct (check_sort_conversion ht hu) as [hc|].
    + exact (ConvSuccess hc).
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
  - (* eta: compare the two applications to a fresh variable *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst A.
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (eta_expansion_typing wfΣ hAs ht) (eta_expansion_typing wfΣ hAs hu)
        (eta_codomain wfΣ hAs)) as [bodies|e no].
      * exact (ConvSuccess (eta_fun_conversion wfΣ hAs ht hu bodies)).
      * exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
  - (* congruence: descend into the two applications *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_domain wfΣ ht) (app_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_codomain wfΣ ht)
        (app_right_codomain wfΣ hu (app_binder wfΣ ht) annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (app_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_head wfΣ ht)
        (app_right_head wfΣ hu (app_binder wfΣ ht) (app_codomain wfΣ ht)
          annots sortsA wsA' sortsB wsB' domains codomains)
        (app_product_sorting wfΣ ht)) as [heads|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (app_argument wfΣ ht)
        (app_right_argument wfΣ hu (app_domain wfΣ ht) domains)
        (app_domain wfΣ ht)) as [arguments|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (app_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains heads arguments)).
  - (* congruence: descend into the two products *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst t u.
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (prod_domain wfΣ ht) (prod_right_domain wfΣ hu sortsA wsA)
        (sort_of_sort_typing (typing_context ht) wsA)) as [domains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      destruct (isconv_view_at budget normalize _ _ _ _ _
        (prod_codomain wfΣ ht)
        (prod_right_codomain wfΣ hu (prod_binder wfΣ ht)
          annots sortsA sortsB wsB domains)
        (sort_of_sort_typing (typing_context (prod_codomain wfΣ ht)) wsB))
        as [codomains|e no];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (prod_conversion wfΣ ht annots sortsA wsA' sortsB wsB'
        domains codomains)).
  - (* record eta: descend into the fields *)
    destruct budget as [|budget].
    + exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
    + subst A.
      destruct (record_field_walk Γ ind md id cd inst args t u declared record
        ht hu (fun a b B sB ha hb hBs =>
          isconv_view_at budget normalize _ _ _ _ _ ha hb hBs)
        0 id.(ind_projs) (fun j pd found => found)) as [fields|];
        [|exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs)].
      exact (ConvSuccess (record_eta_conversion wfΣ declared record ht hu
        (record_fields_all2 fields))).
  - exact (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Defined.

(** Check reflexivity even before asking typing validity for the type's sort. *)
(** The sort of the common type is supplied by the caller: reading it off a
    typing derivation would make that derivation computational. *)
Definition isconv_term_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ t u A s} (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
    conversion_result (∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  destruct (eq_dec t u) as [same|different].
  - exact (ConvSuccess (reflexivity_conversion ht same)).
  - exact (isconv_view_at budget normalize ht hu hAs).
Defined.

Definition isconv_template_view (budget : nat) (normalize : normalization_function (Σ := Σ))
    {Γ A v w} (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
    conversion_result (∥ translated_conversion left right ∥) :=
  isconv_term_view budget normalize left.(translation_typing)
    right.(translation_typing) left.(translation_sorted).

(** These equations hold for an arbitrary backend: the fast branches do not
    evaluate it, even when the shallow reduction budget is zero. *)
Theorem isconv_term_view_reflexive budget normalize {Γ t A s}
    (ht hu : ∥ typing Σ Γ t A ∥) (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) = true.
Proof.
  unfold isconv_term_view. destruct (eq_dec t t) as [same|different].
  - reflexivity.
  - exfalso. apply different. reflexivity.
Qed.

Theorem isconv_view_at_proof budget normalize {Γ t u A}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort sSProp) ∥) :
  conversion_answer (isconv_view_at budget normalize ht hu hAs) = true.
Proof.
  destruct budget; cbn [isconv_view_at]; unfold conversion_viewc at 1;
    destruct (eq_dec t u) as [same|different]; reflexivity.
Qed.

Theorem isconv_term_view_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

(** Equivalence also holds when the caller supplies the sort of the common
    type instead of recovering it through typing validity. *)
Theorem isconv_view_at_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_view_at budget normalize ht hu hAs) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
  split; [apply conversion_result_sound|].
  intro hc. destruct (isconv_view_at budget normalize ht hu hAs) as [yes|e no]; cbn.
  - reflexivity.
  - exfalso. exact (no hc).
Qed.

(** Rejection is exactly the absence of declarative conversion, rather than
    exhaustion of the optimization budget or failure of a shallow check. *)
Theorem isconv_term_view_rejection_iff budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  (conversion_answer (isconv_term_view budget normalize ht hu hAs) = false) <~>
  (∥ cumulSpec0 typing Σ Γ Conv t u A ∥ -> False).
Proof.
  split; [apply conversion_result_rejects|].
  intro no. destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e rejected]; cbn.
  - exfalso. exact (no yes).
  - reflexivity.
Qed.

Theorem isconv_template_view_iff budget normalize {Γ A v w}
    (left : typed_translation (Σ := Σ) Γ A v)
    (right : typed_translation (Σ := Σ) Γ A w) :
  (conversion_answer (isconv_template_view budget normalize left right) = true) <~>
  ∥ translated_conversion left right ∥.
Proof.
  exact (isconv_term_view_iff budget normalize
    left.(translation_typing) right.(translation_typing)
    left.(translation_sorted)).
Qed.

(** Fully expanded specification for the Template translations of two
    well-typed PCUIC terms. The right side is the original [cumulSpec0]
    judgment, with no intermediate conversion alias. *)
Theorem isconv_translated_terms_view_iff budget normalize {Γ t u A s}
    (ht : typing Σ Γ t A) (hu : typing Σ Γ u A) (hAs : typing Σ Γ A (tSort s)) :
  (conversion_answer (isconv_template_view budget normalize
    (translate_typed ht hAs) (translate_typed hu hAs)) = true) <~>
  ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof. exact (isconv_term_view_iff budget normalize (sq ht) (sq hu) (sq hAs)). Qed.

Theorem isconv_term_view_agrees budget normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view budget normalize ht hu hAs) =
  conversion_answer (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs).
Proof.
  destruct (isconv_term_view budget normalize ht hu hAs) as [yes|e no];
    destruct (isconv_term wfΣ hInj hNorm hComparison normalize ht hu hAs) as [yes'|e' no']; cbn.
  - reflexivity.
  - exfalso. exact (no' yes).
  - exfalso. exact (no yes').
  - reflexivity.
Qed.

Theorem isconv_term_view_budget_independent first second normalize {Γ t u A s}
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hAs : ∥ typing Σ Γ A (tSort s) ∥) :
  conversion_answer (isconv_term_view first normalize ht hu hAs) =
  conversion_answer (isconv_term_view second normalize ht hu hAs).
Proof. rewrite !isconv_term_view_agrees. reflexivity. Qed.

End Views.

Arguments shallow_derivation {cf Σ Γ t u} _.
Arguments shallow_elementary {cf Σ Γ t u} _.
Arguments ViewReflexive {cf Σ Γ A t u} _.
Arguments ViewProof {cf Σ Γ A t u} _.
Arguments ViewReduceLeft {cf Σ Γ A t u} _ _.
Arguments ViewReduceRight {cf Σ Γ A t u} _ _.
Arguments ViewProjLeft {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProjRight {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewSort {cf Σ Γ A t u} _ _ _ _.
Arguments ViewEta {cf Σ Γ A t u} _ _ _ _ _ _.
Arguments ViewApp {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewProd {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments ViewRecord {cf Σ Γ A t u} _ _ _ _ _ _ _ _ _.
Arguments ViewDeep {cf Σ Γ A t u}.
