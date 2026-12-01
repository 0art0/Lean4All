(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import CMorphisms.
From MetaRocq.Utils Require Import LibHypsNaming utils.
From MetaRocq.Common Require Import config Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
     PCUICLiftSubst PCUICReflect.

From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From Equations Require Import Equations.
Set Equations With UIP.

Ltac pcuic :=
  try repeat red; cbn in *;
   try (solve [ intuition auto; eauto with pcuic || (try lia || congruence) ]).

#[global]
Instance All2_fold_len {A} P (Γ Δ : list A) : HasLen (All2_fold P Γ Δ) #|Γ| #|Δ| :=
  All2_fold_length.

Implicit Types (cf : checker_flags).

Definition cmp_universe_instance (cmp_univ : Universe.t -> Universe.t -> Prop) : Instance.t -> Instance.t -> Prop :=
  Forall2 cmp_univ.

Definition cmp_universe_instance_dep cmp_univ P' :=
  fun {u u'} (H : cmp_universe_instance cmp_univ u u') => Forall2_dep P' H.

(** Variance-aware comparison of universe instances.

    Pointwise comparison remains available when a variance list does not
    match the instance length. This lets the syntactic relation handle
    ill-formed terms as well as checked declarations. *)

Definition cmp_universe_variance (cmp_univ : Universe.t -> Universe.t -> Prop)  v u u' :=
  match v with
  | Variance.Irrelevant => True
  | Variance.Covariant => cmp_univ  u u'
  | Variance.Invariant => cmp_univ  u u'
  end.

Definition cmp_universe_instance_variance cmp_univ  v u u' :=
  Forall3 (cmp_universe_variance cmp_univ ) v u u'.

Definition global_variance_gen lookup gr napp :=
  match gr with
  | IndRef ind =>
    match lookup_inductive_gen lookup ind with
    | Some (mdecl, idecl) =>
      match destArity [] idecl.(ind_type) with
      | Some (ctx, _) => if (context_assumptions ctx) <=? napp then
          match mdecl.(ind_variance) with
          | Some var => Variance var
          | None => AllEqual
          end
        else AllEqual
      | None => AllEqual
      end
    | None => AllEqual
    end
  | ConstructRef ind k =>
    match lookup_constructor_gen lookup ind k with
    | Some (mdecl, idecl, cdecl) =>
      if (cdecl.(cstr_arity) + mdecl.(ind_npars))%nat <=? napp then
        (** For fully applied constructors, [AllIrrelevant] retains only the
          instance-length check. Their explicit arguments are compared by
          [eq_Construct]. *)
        AllIrrelevant
      else AllEqual
    | _ => AllEqual
    end
  | _ => AllEqual
  end.

Abbreviation global_variance Σ := (global_variance_gen (lookup_env Σ)).

Definition cmp_opt_variance cmp_univ  v :=
  match v with
  | AllEqual => cmp_universe_instance (cmp_univ )
  | AllIrrelevant => fun l l' => #|l| = #|l'|
  | Variance v => fun u u' => cmp_universe_instance (cmp_univ ) u u' \/ cmp_universe_instance_variance cmp_univ  v u u'
  end.

Lemma cmp_universe_universe_variance (cmp_univ : Universe.t -> Universe.t -> Prop)  v u u' :
  RelationClasses.subrelation (cmp_univ ) (cmp_univ ) ->
  cmp_univ  u u' -> cmp_universe_variance cmp_univ  v u u'.
Proof.
  destruct v => //=.
Qed.

Lemma cmp_instance_variance cmp_univ  v u u' :
  RelationClasses.subrelation (cmp_univ ) (cmp_univ ) ->
  #|v| = #|u| ->
  cmp_universe_instance (cmp_univ ) u u' -> cmp_universe_instance_variance cmp_univ  v u u'.
Proof.
  intros Hsub Hlen Hu.
  apply Forall2_triv in Hlen.
  eapply Forall2_Forall2_Forall3 in Hu; tea.
  apply Forall3_impl with (1 := Hu) => v1 u1 u1' [] _ H1.
  now apply cmp_universe_universe_variance.
Qed.

Lemma cmp_instance_opt_variance cmp_univ  v :
  RelationClasses.subrelation (cmp_opt_variance cmp_univ  AllEqual) (cmp_opt_variance cmp_univ  v).
Proof.
  intros u u' H.
  destruct v as [| |v] => //=.
  1: now apply Forall2_length in H.
  now left.
Qed.

Lemma cmp_opt_variance_or_impl cmp_universe1 cmp_universe2 cmp_universe3    v u1 u1' u2 u2' u3 u3' :
  RelationClasses.subrelation (cmp_universe1 ) (cmp_universe1 ) ->
  RelationClasses.subrelation (cmp_universe2 ) (cmp_universe2 ) ->
  (cmp_universe_instance (cmp_universe1 ) u1 u1' -> cmp_universe_instance (cmp_universe2 ) u2 u2' -> cmp_universe_instance (cmp_universe3 ) u3 u3') ->
  (cmp_universe_instance_variance cmp_universe1  v u1 u1' -> cmp_universe_instance_variance cmp_universe2  v u2 u2' -> cmp_universe_instance_variance cmp_universe3  v u3 u3') ->
  (#|u1| = #|u1'| -> #|u2| = #|u2'| -> #|u1| = #|u2|) ->
  cmp_universe_instance (cmp_universe1 ) u1 u1' \/ cmp_universe_instance_variance cmp_universe1  v u1 u1' ->
  cmp_universe_instance (cmp_universe2 ) u2 u2' \/ cmp_universe_instance_variance cmp_universe2  v u2 u2' ->
  cmp_universe_instance (cmp_universe3 ) u3 u3' \/ cmp_universe_instance_variance cmp_universe3  v u3 u3'.
Proof.
  intros Hsub1 Hsub2 Hl Hr e [H|H] [H'|H']; [left; apply Hl| right; apply Hr ..]; auto.
  all: apply cmp_instance_variance; tas.
  - rw e.
    all: eapply Forall2_length; tea.
    + eapply @Forall3_Forall2_right with (Q := fun _ _ => True); eauto.
    + eapply @Forall3_Forall2_left with (Q := fun _ _ => True); eauto.
  - rw -e.
    all: eapply Forall2_length; tea.
    + eapply @Forall3_Forall2_right with (Q := fun _ _ => True); eauto.
    + eapply @Forall3_Forall2_left with (Q := fun _ _ => True); eauto.
Qed.

Definition cmp_global_instance_gen Σ cmp_universe  gr napp :=
  cmp_opt_variance cmp_universe  (global_variance_gen Σ gr napp).

Abbreviation cmp_global_instance Σ := (cmp_global_instance_gen (lookup_env Σ)).

Definition cmp_ind_universes {cf:checker_flags} (Σ : global_env_ext) ind n i i' :=
  cmp_global_instance Σ (eq_universe (global_ext_constraints Σ))  (IndRef ind) n i i'.

Lemma cmp_universe_instance_impl R R' :
  RelationClasses.subrelation R R' ->
  RelationClasses.subrelation (cmp_universe_instance R) (cmp_universe_instance R').
Proof.
  intros H x y xy. eapply Forall2_impl; tea; unfold on_rel; auto.
Qed.

Lemma cmp_universe_instance_impl' R R' :
  RelationClasses.subrelation R R' ->
  forall u u', cmp_universe_instance R u u' -> cmp_universe_instance R' u u'.
Proof.
  intros H x y xy. eapply Forall2_impl; tea; unfold on_rel; auto.
Qed.

Lemma cmp_universe_variance_impl R R'   v :
  RelationClasses.subrelation (R ) (R' ) ->
  RelationClasses.subrelation (R ) (R' ) ->
  RelationClasses.subrelation (cmp_universe_variance R  v) (cmp_universe_variance R'  v).
Proof.
  intros HConv Hcmp x y.
  destruct v => //=.
  all: unfold on_rel; now auto.
Qed.

Lemma cmp_universe_instance_variance_impl R R'   v :
  RelationClasses.subrelation (R ) (R' ) ->
  RelationClasses.subrelation (R ) (R' ) ->
  RelationClasses.subrelation (cmp_universe_instance_variance R  v) (cmp_universe_instance_variance R'  v).
Proof.
  intros HConv Hcmp x y xy.
  eapply Forall3_impl; tea.
  intros ???.
  now apply cmp_universe_variance_impl.
Qed.

(** Alpha equality leaves everything but the binder's name alone, the sort a
    declaration records included. *)
Inductive eq_decl_upto_names : context_decl -> context_decl -> Type :=
  | compare_vass {na na' s T} :
    eq_binder_annot na na' -> eq_decl_upto_names (vass na s T) (vass na' s T)
  | compare_vdef {na na' s b T} :
    eq_binder_annot na na' -> eq_decl_upto_names (vdef na s b T) (vdef na' s b T).
From MetaRocq.Utils Require Import MRNoConfusion.

Derive Signature NoConfusion for eq_decl_upto_names.
#[global] Hint Constructors eq_decl_upto_names : pcuic.

(** The SYNTACTIC declaration comparison keeps a declaration's recorded sort
    fixed, as [eq_decl_upto_names] does: it is the relation the nameless and
    lifting lemmas are stated at, where the two declarations come from one
    term.  The TYPED one, [conv_decls], compares the two sorts instead,
    because a universe instance moves a recorded sort. *)
Definition compare_decls cmp_term  := PCUICConversion.All_decls_alpha  eq cmp_term.

Abbreviation eq_context_upto_names := (All2 eq_decl_upto_names).

Abbreviation eq_context_gen cmp_term  :=
  (All2_fold (fun _ _ => compare_decls (fun  t t' _ => cmp_term  t t') )).

#[global]
Polymorphic Instance compare_decl_refl cmp_term  :
  CRelationClasses.Reflexive (cmp_term ) ->
  CRelationClasses.Reflexive (cmp_term ) ->
  CRelationClasses.Reflexive (compare_decls (fun  x y _ => cmp_term  x y) ).
Proof.
  intros heq hle d.
  destruct d as [na [b|] ty]; constructor; auto; try reflexivity. all:exact sSProp.
Qed.

#[global]
Polymorphic Instance compare_decl_sym cmp_term  :
  CRelationClasses.Symmetric (cmp_term ) ->
  CRelationClasses.Symmetric (cmp_term ) ->
  CRelationClasses.Symmetric (compare_decls (fun  x y _ => cmp_term  x y) ).
Proof.
  intros heq hle d d' []; constructor; auto; now symmetry.
Qed.

#[global]
Polymorphic Instance compare_decl_trans cmp_term  :
  CRelationClasses.Transitive (cmp_term ) ->
  CRelationClasses.Transitive (cmp_term ) ->
  CRelationClasses.Transitive (compare_decls (fun  x y _ => cmp_term  x y) ).
Proof.
  intros hle hre x y z h h'; depelim h; depelim h'; constructor; auto;
  etransitivity; eauto.
Qed.

#[global]
Polymorphic Instance eq_decl_upto_names_refl :
  CRelationClasses.Reflexive eq_decl_upto_names.
Proof.
  intros d.
  destruct d as [na [b|] ty]; constructor; auto; reflexivity.
Qed.

#[global]
Polymorphic Instance eq_decl_upto_names_sym :
  CRelationClasses.Symmetric eq_decl_upto_names.
Proof.
  intros d d' []; constructor; auto; now symmetry.
Qed.

#[global]
Polymorphic Instance eq_decl_upto_names_trans :
  CRelationClasses.Transitive eq_decl_upto_names.
Proof.
  intros x y z h h'; depelim h; depelim h'; constructor; auto;
  etransitivity; eauto.
Qed.

#[global]
Instance alpha_eq_reflexive : CRelationClasses.Reflexive eq_context_upto_names.
Proof.
  intros x. eapply All2_refl. reflexivity.
Qed.

#[global]
Instance alpha_eq_symmmetric : CRelationClasses.Symmetric eq_context_upto_names.
Proof.
  intros x. eapply All2_symP. tc.
Qed.

#[global]
Instance alpha_eq_trans : CRelationClasses.Transitive eq_context_upto_names.
Proof.
  intros x y z. apply All2_trans. tc.
Qed.

#[global]
Polymorphic Instance eq_context_refl cmp_term  :
  CRelationClasses.Reflexive (cmp_term ) ->
  CRelationClasses.Reflexive (cmp_term ) ->
  CRelationClasses.Reflexive (eq_context_gen cmp_term ).
Proof.
  intros heq hle x.
  eapply All2_fold_refl.
  intros. reflexivity.
Qed.

#[global]
Polymorphic Instance eq_context_sym cmp_term  :
  CRelationClasses.Symmetric (cmp_term ) ->
  CRelationClasses.Symmetric (cmp_term ) ->
  CRelationClasses.Symmetric (eq_context_gen cmp_term ).
Proof.
  intros heq hle x.
  eapply All2_fold_sym.
  intros. now symmetry.
Qed.

#[global]
Polymorphic Instance eq_context_trans cmp_term  :
  CRelationClasses.Transitive (cmp_term ) ->
  CRelationClasses.Transitive (cmp_term ) ->
  CRelationClasses.Transitive (eq_context_gen cmp_term ).
Proof.
  intros hr x y z.
  eapply All2_fold_trans; intros.
  now transitivity y0.
Qed.

(** The annotation of an application node is DUPLICATED data: it repeats the
    product the head's type presents at that step.  Two nodes are compared by
    comparing their annotations field by field, at the same relations, because
    the annotation is determined by that type only up to conversion. *)
Definition eq_annot (eq_term : term -> term -> Type) (eq_sort : sort -> sort -> Prop)
    (a a' : app_annot) :=
  Box (eq_binder_annot a.(aa_name) a'.(aa_name)) ×
  Box (eq_sort a.(aa_sdom) a'.(aa_sdom)) ×
  Box (eq_sort a.(aa_scod) a'.(aa_scod)) ×
  eq_term a.(aa_dom) a'.(aa_dom) ×
  eq_term a.(aa_cod) a'.(aa_cod) ×
  eq_term a.(aa_arg) a'.(aa_arg).

Definition eq_spine eq_term eq_sort := All2 (eq_annot eq_term eq_sort).

Definition eq_predicate (eq_term : term -> term -> Type) eq_universe
    (eq_sort : sort -> sort -> Prop) p p' :=
  All2 eq_term p.(pparams) p'.(pparams) ×
  All2 eq_term p.(pindices) p'.(pindices) ×
  Box (eq_sort p.(psort) p'.(psort)) ×
  Box (cmp_universe_instance eq_universe p.(puinst) p'.(puinst)) ×
  eq_context_upto_names p.(pcontext) p'.(pcontext) ×
  eq_term p.(preturn) p'.(preturn).

Definition eq_branch (eq_term : term -> term -> Type) br br' :=
  eq_context_upto_names br.(bcontext) br'.(bcontext) ×
  eq_term br.(bbody) br'.(bbody).

Definition eq_branches eq_term brs brs' := All2 (eq_branch eq_term) brs brs'.

Definition eq_mfixpoint (eq_term : term -> term -> Type)
    (eq_sort : sort -> sort -> Prop) mfix mfix' :=
  All2 (fun d d' =>
    eq_term d.(dtype) d'.(dtype) ×
    eq_term d.(dbody) d'.(dbody) ×
    Box (d.(rarg) = d'.(rarg)) ×
    Box (eq_binder_annot d.(dname) d'.(dname)) ×
    Box (eq_sort d.(dsort) d'.(dsort))
  ) mfix mfix'.


(** ** Syntactic equality up to universes

    Binder names used only for printing are ignored. *)

(** [napp] counts the surrounding applications. Application heads increase
    this count; annotations and arguments are compared at count zero.
    Saturated inductive and constructor nodes use their own argument count
    when looking up variance information. *)

Reserved Notation " Σ ⊢ t ==[ napp ] u" (at level 50, t, u at next level,
  format "Σ  ⊢  t  ==[ napp ]  u").

Inductive eq_term_upto_univ_napp Σ
  (cmp_universe : Universe.t -> Universe.t -> Prop)
  (cmp_sort : sort -> sort -> Prop)
   (napp : nat) : term -> term -> Type :=
| eq_Rel : forall n,
    Σ ⊢ tRel n ==[ napp ] tRel n

| eq_Evar : forall e args args',
    All2 (fun arg arg' => (Σ ⊢ arg ==[ 0 ] arg')) args args' ->
    Σ ⊢ tEvar e args ==[ napp ] tEvar e args'

| eq_Var : forall id,
    Σ ⊢ tVar id ==[ napp ] tVar id

| eq_Sort : forall s s',
    cmp_sort  s s' ->
    Σ ⊢ tSort s  ==[ napp ] tSort s'

(** An application compares its stored domain, codomain and argument at
    application count zero. Its head is compared at [S napp]. *)
| eq_App : forall na na' sA sA' sB sB' A A' B B' t t' u u',
    eq_binder_annot na na' ->
    cmp_sort  sA sA' ->
    cmp_sort  sB sB' ->
    Σ ⊢ A ==[ 0 ] A' ->
    Σ ⊢ B ==[ 0 ] B' ->
    Σ ⊢ t ==[ S napp ] t' ->
    Σ ⊢ u ==[ 0 ] u' ->
    Σ ⊢ tApp na sA sB A B t u ==[ napp ] tApp na' sA' sB' A' B' t' u'

| eq_Const : forall c u u',
    cmp_universe_instance (cmp_universe ) u u' ->
    Σ ⊢ tConst c u ==[ napp ] tConst c u'

(** Inductives and constructors store their full argument lists. Variance
    lookup uses the length of that list, independently of a surrounding
    application's [napp]. Each argument is compared at count zero. *)
| eq_Ind : forall i u u' args args',
    cmp_global_instance Σ cmp_universe  (IndRef i) #|args| u u' ->
    All2 (fun arg arg' => Σ ⊢ arg ==[ 0 ] arg') args args' ->
    Σ ⊢ tInd i u args ==[ napp ] tInd i u' args'

| eq_Construct : forall i k u u' args args',
    cmp_global_instance Σ cmp_universe  (ConstructRef i k) #|args| u u' ->
    All2 (fun arg arg' => Σ ⊢ arg ==[ 0 ] arg') args args' ->
    Σ ⊢ tConstruct i k u args ==[ napp ] tConstruct i k u' args'

(** A lambda compares its domain, codomain and body at application count
    zero, and compares both stored sort annotations with [cmp_sort]. *)
| eq_Lambda : forall na na' sA sA' sB sB' ty ty' cod cod' t t',
    eq_binder_annot na na' ->
    cmp_sort  sA sA' ->
    cmp_sort  sB sB' ->
    Σ ⊢ ty ==[ 0 ] ty' ->
    Σ ⊢ cod ==[ 0 ] cod' ->
    Σ ⊢ t ==[ 0 ] t' ->
    Σ ⊢ tLambda na sA sB ty cod t ==[ napp ] tLambda na' sA' sB' ty' cod' t'

(** Products compare their domain and codomain at application count zero,
    and compare both stored sort annotations with [cmp_sort]. *)
| eq_Prod : forall na na' sA sA' sB sB' a a' b b',
    eq_binder_annot na na' ->
    cmp_sort  sA sA' ->
    cmp_sort  sB sB' ->
    Σ ⊢ a ==[ 0 ] a' ->
    Σ ⊢ b ==[ 0 ] b' ->
    Σ ⊢ tProd na sA sB a b ==[ napp ] tProd na' sA' sB' a' b'

(** A let records the type of its body, which is duplicated data. *)
| eq_LetIn : forall na na' sB sB' t t' ty ty' u u' T T',
    eq_binder_annot na na' ->
    cmp_sort  sB sB' ->
    Σ ⊢ t ==[ 0 ] t' ->
    Σ ⊢ ty ==[ 0 ] ty' ->
    Σ ⊢ u ==[ 0 ] u' ->
    Σ ⊢ T ==[ 0 ] T' ->
    Σ ⊢ tLetIn na sB t ty u T ==[ napp ] tLetIn na' sB' t' ty' u' T'

| eq_Case : forall indn p p' c c' brs brs',
    eq_predicate (fun t t' => Σ ⊢ t ==[ 0 ] t') (cmp_universe )
      (cmp_sort ) p p' ->
    Σ ⊢ c ==[ 0 ] c' ->
    eq_branches (fun t t' => Σ ⊢ t ==[ 0 ] t') brs brs' ->
    Σ ⊢ tCase indn p c brs ==[ napp ] tCase indn p' c' brs'

(** A projection records the scrutinee's instance and parameters, and the
    sort of the instantiated projection type. *)
| eq_Proj : forall p u u' pars pars' s s' c c',
    cmp_universe_instance (cmp_universe ) u u' ->
    All2 (fun t t' => Σ ⊢ t ==[ 0 ] t') pars pars' ->
    cmp_sort  s s' ->
    Σ ⊢ c ==[ 0 ] c' ->
    Σ ⊢ tProj p u pars s c ==[ napp ] tProj p u' pars' s' c'

| eq_Fix : forall mfix mfix' idx,
    eq_mfixpoint (fun t t' => Σ ⊢ t ==[ 0 ] t') (cmp_sort ) mfix mfix' ->
    Σ ⊢ tFix mfix idx ==[ napp ] tFix mfix' idx

| eq_CoFix : forall mfix mfix' idx,
    eq_mfixpoint (fun t t' => Σ ⊢ t ==[ 0 ] t') (cmp_sort ) mfix mfix' ->
    Σ ⊢ tCoFix mfix idx ==[ napp ] tCoFix mfix' idx

| eq_Prim i i' :
    onPrims (fun t t' => Σ ⊢ t ==[ 0 ] t') (cmp_universe ) i i' ->
    Σ ⊢ tPrim i ==[ napp ] tPrim i'

(** Both sorts of a lift are compared for conversion. *)
| eq_Up s s' t t' A A' :
    cmp_sort  s t ->
    cmp_sort  s' t' ->
    Σ ⊢ A ==[ 0 ] A' ->
    Σ ⊢ tUp s s' A ==[ napp ] tUp t t' A'

(** An arity lift compares its arity, its target sort and its function. *)
| eq_UpA T T' s' t' f f' :
    Σ ⊢ T ==[ 0 ] T' ->
    cmp_sort s' t' ->
    Σ ⊢ f ==[ 0 ] f' ->
    Σ ⊢ tUpA T s' f ==[ napp ] tUpA T' t' f'
| eq_Nat ind value : Σ ⊢ tNat ind value ==[ napp ] tNat ind value
(** String literals with the same names and payload, through their expansions. *)
| eq_Str n p e e' :
    Σ ⊢ e ==[ 0 ] e' ->
    Σ ⊢ tStr n p e ==[ napp ] tStr n p e'

where " Σ ⊢ t ==[ napp ] u " := (eq_term_upto_univ_napp Σ _ _  napp t u) : type_scope.

Abbreviation eq_term_upto_univ Σ cmp_universe cmp_sort  := (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  0) (only parsing).

(* ** Syntactic equality up to universe constraints *)

Definition eq_term_napp `{checker_flags} Σ φ  napp (t u : term) :=
  eq_term_upto_univ_napp Σ (eq_universe φ) (eq_sort φ)  napp t u.

Definition eq_term `{checker_flags} Σ φ  (t u : term) :=
  eq_term_upto_univ Σ (eq_universe φ) (eq_sort φ)  t u.

(* ** Equality of optional terms, declarations and contexts *)

Definition eq_opt_term `{checker_flags}  Σ φ (t u : option term) :=
  match t, u with
  | Some t, Some u => eq_term Σ φ  t u
  | None, None => True
  | _, _ => False
  end.

Definition eq_decl `{checker_flags} Σ φ  (d d' : context_decl) :=
  compare_decls (fun  x y _ => eq_term Σ φ  x y)  d d'.

Definition eq_context `{checker_flags} Σ φ  (Γ Δ : context) :=
  eq_context_gen (eq_term Σ φ)  Γ Δ.

Abbreviation eq_context_upto Σ cmp_universe cmp_sort  :=
  (eq_context_gen ( eq_term_upto_univ Σ cmp_universe cmp_sort ) ).

(* TODO MOVE *)
#[global]
Existing Instance All2_symP.

(* TODO MOVE *)
#[global]
Existing Instance Forall2_symP.

#[global]
Instance cmp_universe_instance_refl cmp_universe :
  RelationClasses.Reflexive cmp_universe ->
  RelationClasses.Reflexive (cmp_universe_instance cmp_universe).
Proof.
  intros refl_univ u.
  apply Forall2_same; reflexivity.
Qed.

#[global]
Instance cmp_universe_instance_sym cmp_universe :
  RelationClasses.Symmetric cmp_universe ->
  RelationClasses.Symmetric (cmp_universe_instance cmp_universe).
Proof. intros tRe x y. now eapply Forall2_symP. Qed.

#[global]
Instance cmp_universe_instance_trans cmp_universe :
  RelationClasses.Transitive cmp_universe ->
  RelationClasses.Transitive (cmp_universe_instance cmp_universe).
Proof. intros tRe x y z. eapply Forall2_trans. tc. Qed.

#[global]
Instance cmp_universe_variance_sym cmp_universe  v :
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_universe_variance cmp_universe  v).
Proof.
  intros univ_sym univ_sym' u u' u''.
  destruct v as [| |] => //=.
  all: now symmetry.
Qed.

#[global]
Instance cmp_universe_variance_trans cmp_universe  v :
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe_variance cmp_universe  v).
Proof.
  intros univ_trans univ_trans' u u' u''.
  destruct v as [| |] => //=.
  all: now etransitivity.
Qed.

#[global]
Instance cmp_universe_instance_variance_sym cmp_universe  v :
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_universe_instance_variance cmp_universe  v).
Proof.
  intros univ_sym univ_sym' u u'.
  apply Forall3_symP. tc.
Qed.

#[global]
Instance cmp_universe_instance_variance_trans cmp_universe  v :
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe_instance_variance cmp_universe  v).
Proof.
  intros univ_trans univ_trans' u u' u''.
  apply Forall3_transP. tc.
Qed.

#[global]
Instance cmp_global_instance_refl Σ cmp_universe  gr napp :
  RelationClasses.Reflexive (cmp_universe ) ->
  RelationClasses.Reflexive (cmp_universe ) ->
  RelationClasses.Reflexive (cmp_global_instance Σ cmp_universe  gr napp).
Proof.
  intros rRE rRle.
  unfold cmp_global_instance_gen.
  destruct global_variance_gen as [| |v] => //= u.
  - now apply cmp_universe_instance_refl.
  - left. now apply cmp_universe_instance_refl.
Qed.

#[global]
Instance cmp_global_instance_sym Σ cmp_universe  gr napp :
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_global_instance Σ cmp_universe  gr napp).
Proof.
  intros univ_sym univ_sym'.
  unfold cmp_global_instance_gen.
  destruct global_variance_gen as [| |v] => //= u u'.
  - now symmetry.
  - intros [H | H]; [left|right].
    all: now symmetry.
Qed.

#[global]
Instance cmp_global_instance_trans Σ cmp_universe  gr napp :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_global_instance Σ cmp_universe  gr napp).
Proof.
  intros univ_sub univ_trans univ_trans'.
  unfold cmp_global_instance_gen.
  destruct global_variance_gen as [| |v] => //= u u' u''.
  1,2: now etransitivity.

  apply cmp_opt_variance_or_impl; tas.
  all: now etransitivity.
Qed.

#[global]
Instance eq_binder_annot_equiv {A} : RelationClasses.Equivalence (@eq_binder_annot A A).
Proof.
  split.
  - red. reflexivity.
  - red; now symmetry.
  - intros x y z; unfold eq_binder_annot.
    apply transitivity.
Qed.

Definition eq_binder_annot_refl {A} x : @eq_binder_annot A A x x.
Proof. reflexivity. Qed.

#[global]
Hint Resolve eq_binder_annot_refl : core.


Lemma eq_binder_relevances_refl (x : list aname) : All2 (on_rel eq binder_relevance) x x.
Proof. now eapply All_All2_refl, All_refl. Qed.
#[global]
Hint Resolve eq_binder_relevances_refl : core.

Lemma onctx_eq_ctx P ctx cmp_term  :
  onctx P ctx ->
  (forall x, P x -> cmp_term  x x) ->
  (forall x, P x -> cmp_term  x x) ->
  eq_context_gen cmp_term  ctx ctx.
Proof.
  intros onc HP HP'.
  induction onc.
  - constructor; auto.
  - constructor; auto; simpl.
    destruct x as [na [b|] ty s]; destruct p; simpl in *;
    constructor; auto.
Qed.

#[global]
Polymorphic Instance creflexive_eq A : CRelationClasses.Reflexive (@eq A).
Proof. intro x. constructor. Qed.

#[global]
Polymorphic Instance eq_annot_refl Re Rs :
  CRelationClasses.Reflexive Re ->
  RelationClasses.Reflexive Rs ->
  CRelationClasses.Reflexive (eq_annot Re Rs).
Proof.
  intros hre hrs a. unfold eq_annot; intuition auto; reflexivity.
Qed.

#[global]
Polymorphic Instance eq_spine_refl Re Rs :
  CRelationClasses.Reflexive Re ->
  RelationClasses.Reflexive Rs ->
  CRelationClasses.Reflexive (eq_spine Re Rs).
Proof.
  intros hre hrs l. apply All2_same; reflexivity.
Qed.

#[global]
Polymorphic Instance eq_predicate_refl Re Ru Rs :
  CRelationClasses.Reflexive Re ->
  RelationClasses.Reflexive Ru ->
  RelationClasses.Reflexive Rs ->
  CRelationClasses.Reflexive (eq_predicate Re Ru Rs).
Proof.
  intros hre hru hrs.
  intros p. unfold eq_predicate; intuition auto; try reflexivity.
  all: try solve [apply box; reflexivity].
  all: eapply All2_same; reflexivity.
Qed.

#[global]
Polymorphic Instance eq_branches_refl Re :
  CRelationClasses.Reflexive Re ->
  CRelationClasses.Reflexive (eq_branches Re).
Proof.
  intros hre.
  intros brs. unfold eq_branches, eq_branch.
  apply All2_same. intuition auto; try reflexivity.
Qed.

#[global]
Polymorphic Instance eq_mfixpoint_refl Re Rs :
  CRelationClasses.Reflexive Re ->
  RelationClasses.Reflexive Rs ->
  CRelationClasses.Reflexive (eq_mfixpoint Re Rs).
Proof.
  intros hre hrs.
  intros mfix.
  apply All2_same. intuition auto; try reflexivity.
Qed.


#[global]
Polymorphic Instance eq_term_upto_univ_refl Σ cmp_universe cmp_sort  napp :
  RelationClasses.Reflexive (cmp_universe ) ->
  RelationClasses.Reflexive (cmp_universe ) ->
  RelationClasses.Reflexive (cmp_sort ) ->
  RelationClasses.Reflexive (cmp_sort ) ->
  Reflexive (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  napp).
Proof.
  intros refl_univ refl_univ' refl_sort refl_sort' t.
  induction t in napp, refl_univ', refl_sort' |- * using term_forall_list_ind.
  all: simpl.
  all: try constructor. all: eauto.
  all: try reflexivity.
  all: try solve [eapply All_All2 ; eauto].
  1: (unfold eq_predicate; destruct X as [ap [ai [ac rr]]];
      repeat split; eauto; try reflexivity;
      eapply All_All2; eauto).
  1: (unfold eq_branches, eq_branch; eapply All_All2; eauto;
      intros br [_ ?]; split; eauto; reflexivity).
  1-2: (unfold eq_mfixpoint; eapply All_All2; eauto; simpl; intuition eauto; reflexivity).
  1: (destruct p as [? []]; constructor; cbn in X; intuition eauto; eapply All_All2; eauto).
Qed.

#[global]
Polymorphic Instance All2_eq_refl Σ cmp_universe cmp_sort :
  RelationClasses.Reflexive (cmp_universe ) ->
  RelationClasses.Reflexive (cmp_sort ) ->
  CRelationClasses.Reflexive (All2 (eq_term_upto_univ Σ cmp_universe cmp_sort )).
Proof using Type.
  intros h h' x. apply All2_same. reflexivity.
Qed.

#[global]
Instance compare_term_refl {cf}  {Σ : global_env} φ : Reflexive (eq_term Σ φ ).
Proof. eapply eq_term_upto_univ_refl; tc. Qed.

Derive Signature for eq_term_upto_univ_napp.

#[global]
Polymorphic Instance eq_term_upto_univ_sym Σ cmp_universe cmp_sort  napp :
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_sort ) ->
  RelationClasses.Symmetric (cmp_sort ) ->
  Symmetric (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  napp).
Proof.
  intros sym_univ sym_univ' sym_sort sym_sort' u v e.
  pose proof (@RelationClasses.symmetry _ (@eq_binder_annot name name) _).
  induction u in napp, sym_univ', sym_sort', v, e |- * using term_forall_list_ind.
  all: dependent destruction e.
  all: try solve [
    econstructor ; eauto ;
    try eapply Forall2_symP ; eauto ; easy
  ].
  1: (econstructor; apply All2_sym; solve_all).
  (* A fully applied node's variance comparison is read at the length of ITS
     arguments, so symmetry rewrites that length along the arguments. *)
  1: (eapply eq_Ind; [rw -(All2_length a); now symmetry|apply All2_sym; solve_all]).
  1: (eapply eq_Construct; [rw -(All2_length a); now symmetry|apply All2_sym; solve_all]).
  1: (destruct X as [ap [ai [ac rr]]];
      destruct e as (r & ri & [rs] & [ru] & eq & ?);
      econstructor; unfold eq_predicate, eq_branches, eq_branch in *;
      repeat split; eauto; try now symmetry;
      try (eapply All2_sym; solve_all);
      try (apply All2_symP; solve_all; tc);
      try solve [apply box; now symmetry]).
  1: (eapply All2_sym; eapply (All2_All_mix_left ap) in r; eapply All2_impl; [exact r|];
      intros ? ? [hx hr]; now eapply hx).
  1: (eapply All2_sym; eapply (All2_All_mix_left ai) in ri; eapply All2_impl; [exact ri|];
      intros ? ? [hx hr]; now eapply hx).
  1: (eapply All2_sym; eapply (All2_All_mix_left X0) in e1; eapply All2_impl; [exact e1|];
      intros ? ? [[hc hb] [? ?]]; split; [now symmetry|eauto]).
  1: (eapply eq_Proj; [now symmetry | | now symmetry | eauto];
      eapply All2_sym; eapply (All2_All_mix_left X) in a;
      eapply All2_impl; [exact a|]; intros ? ? [hx hr]; now eapply hx).
  1: (eapply eq_Fix; unfold eq_mfixpoint in *; apply All2_sym; solve_all; repeat match goal with h : Box _ |- _ => destruct h end; try apply box; now symmetry).
  1: (eapply eq_CoFix; unfold eq_mfixpoint in *; apply All2_sym; solve_all; repeat match goal with h : Box _ |- _ => destruct h end; try apply box; now symmetry).
  1: (econstructor; depelim o; cbn in X; constructor; intuition eauto;
      eapply All2_All_mix_left in a0 as h; eauto; cbn in h; eapply All2_sym; solve_all).
Qed.

#[global]
Polymorphic Instance eq_annot_sym Re Rs :
  CRelationClasses.Symmetric Re ->
  RelationClasses.Symmetric Rs ->
  CRelationClasses.Symmetric (eq_annot Re Rs).
Proof.
  intros hre hrs a a' ([names] & [domains] & [codomains] & domain & codomain & arg).
  repeat split; now symmetry.
Qed.

#[global]
Polymorphic Instance eq_spine_sym Re Rs :
  CRelationClasses.Symmetric Re ->
  RelationClasses.Symmetric Rs ->
  CRelationClasses.Symmetric (eq_spine Re Rs).
Proof.
  intros hre hrs l l' h. eapply All2_sym, All2_impl; tea. intros; now symmetry.
Qed.

#[global]
Polymorphic Instance eq_predicate_sym Re Ru Rs :
  CRelationClasses.Symmetric Re ->
  RelationClasses.Symmetric Ru ->
  RelationClasses.Symmetric Rs ->
  CRelationClasses.Symmetric (eq_predicate Re Ru Rs).
Proof.
  intros hre hru hrs.
  intros p q (params & indices & [sorts] & [instances] & context & returns).
  repeat split; try now symmetry.
Qed.

#[global]
Instance compare_term_sym {cf} Σ φ : Symmetric (eq_term Σ φ ).
Proof.
  now intros t u; unfold eq_term; cbn; symmetry.
Qed.

#[global]
Polymorphic Instance eq_annot_trans Re Rs :
  CRelationClasses.Transitive Re ->
  RelationClasses.Transitive Rs ->
  CRelationClasses.Transitive (eq_annot Re Rs).
Proof.
  intros hre hrs a a' a''
    ([names] & [domains] & [codomains] & domain & codomain & arg)
    ([names'] & [domains'] & [codomains'] & domain' & codomain' & arg').
  repeat split; now etransitivity.
Qed.

#[global]
Polymorphic Instance eq_spine_trans Re Rs :
  CRelationClasses.Transitive Re ->
  RelationClasses.Transitive Rs ->
  CRelationClasses.Transitive (eq_spine Re Rs).
Proof.
  intros hre hrs l l' l'' h h'. eapply All2_trans; tea. tc.
Qed.

#[global]
Polymorphic Instance eq_predicate_trans Re Ru Rs :
  CRelationClasses.Transitive Re ->
  RelationClasses.Transitive Ru ->
  RelationClasses.Transitive Rs ->
  CRelationClasses.Transitive (eq_predicate Re Ru Rs).
Proof.
  intros hre hru hrs.
  intros p q r
    (params & indices & [sorts] & [instances] & context & returns)
    (params' & indices' & [sorts'] & [instances'] & context' & returns').
  repeat split; try solve [etransitivity; eassumption].
  all: try solve [eapply All2_trans; [tc|eassumption|eassumption]].
Qed.

#[global]
Polymorphic Instance eq_term_upto_univ_trans Σ cmp_universe cmp_sort  napp :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_universe ) ->
  RelationClasses.Transitive (cmp_sort ) ->
  RelationClasses.Transitive (cmp_sort ) ->
  Transitive (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  napp).
Proof.
  intros sub_univ trans_univ trans_univ' trans_sort trans_sort' u v w e1 e2.
  pose proof (@RelationClasses.transitivity _ (@eq_binder_annot name name) _).
  assert (RelationClasses.subrelation (cmp_universe ) (cmp_universe )) by reflexivity.
  induction u in napp, sub_univ, trans_univ', trans_sort', v, w, e1, e2 |- * using term_forall_list_ind.
  all: dependent destruction e1.
  all: try solve [ eauto ].
  all: try solve [
    dependent destruction e2 ; econstructor ; eauto ;
    try now etransitivity
  ].
  - dependent destruction e2.
    econstructor.
    eapply All2_All_mix_left in X as h; eauto.
    eapply All2_trans'; tea.
    intros u v w [[IH]]. now eapply IH.
  (* A fully applied node's variance comparison is read at the length of ITS
     arguments, so transitivity rewrites that length along the arguments. *)
  - dependent destruction e2.
    eapply eq_Ind; [rw -(All2_length a) in c0; now etransitivity|].
    eapply All2_All_mix_left in X as h; eauto.
    eapply All2_trans'; tea.
    intros ? ? ? [[IH]]. now eapply IH.
  - dependent destruction e2.
    eapply eq_Construct; [rw -(All2_length a) in c0; now etransitivity|].
    eapply All2_All_mix_left in X as h; eauto.
    eapply All2_trans'; tea.
    intros ? ? ? [[IH]]. now eapply IH.
  - dependent destruction e2.
    destruct X as [ap [ai [ac rr]]].
    destruct e as (r & ri & [rs] & [ru] & eqc & er).
    destruct e2 as (r' & ri' & [rs'] & [ru'] & eqc' & er').
    econstructor; unfold eq_predicate, eq_branches, eq_branch in *.
    + repeat split.
      * eapply All2_trans'; [|exact (All2_All_mix_left ap r)|exact r'].
        intros ? ? ? [[IH ?] ?]. now eapply IH.
      * eapply All2_trans'; [|exact (All2_All_mix_left ai ri)|exact ri'].
        intros ? ? ? [[IH ?] ?]. now eapply IH.
      * now etransitivity.
      * now etransitivity.
      * eapply alpha_eq_trans; eassumption.
      * eapply rr; tea.
    + eauto.
    + eapply All2_All_mix_left in X0 as h; eauto.
      eapply All2_trans'; [|exact h|exact e4].
      intros x y z [[[hc hb] [eb1 eb2]] [eb1' eb2']].
      split; [eapply alpha_eq_trans; eassumption|eauto].
  - dependent destruction e2.
    eapply eq_Proj; eauto.
    * now etransitivity.
    * eapply All2_trans'; [|exact (All2_All_mix_left X a)|exact a0].
      intros ? ? ? [[IH ?] ?]. now eapply IH.
  - dependent destruction e2.
    econstructor. unfold eq_mfixpoint in *.
    eapply All2_All_mix_left in X as h; eauto.
    eapply All2_trans'; tea.
    intros u v w [[[IHt IHb] (?&?&[?]&[?]&[?])] (?&?&[?]&[?]&[?])]. repeat split; eauto.
    all: now etransitivity.
  - dependent destruction e2.
    econstructor. unfold eq_mfixpoint in *.
    eapply All2_All_mix_left in X as h; eauto.
    eapply All2_trans'; tea.
    intros u v w [[[IHt IHb] (?&?&[?]&[?]&[?])] (?&?&[?]&[?]&[?])]. repeat split; eauto.
    all: now etransitivity.
  - dependent destruction e2; constructor.
    depelim o; tas. depelim o0. constructor; destruct X as (hty & hdef & harr); eauto.
    eapply All2_All_mix_left in harr as h; eauto.
    eapply All2_trans'; tea.
    intros ??? [[IH]]; repeat split; eauto.
Qed.

#[global]
Instance compare_term_trans {cf}  Σ φ : Transitive (eq_term Σ φ ).
Proof. apply eq_term_upto_univ_trans; tc. Qed.

#[global]
Polymorphic Instance eq_term_upto_univ_equiv Σ cmp_universe cmp_sort :
  RelationClasses.Equivalence (cmp_universe ) ->
  RelationClasses.Equivalence (cmp_sort ) ->
  Equivalence (eq_term_upto_univ Σ cmp_universe cmp_sort ).
Proof.
  constructor. all: exact _.
Defined.

#[global]
Polymorphic Instance eq_context_equiv {cf} Σ φ : Equivalence (eq_context_gen (eq_term Σ φ) ).
Proof.
  constructor; try exact _.
Qed.

#[global]
Polymorphic Instance eq_term_equiv {cf:checker_flags} Σ φ : Equivalence (eq_term Σ φ).
Proof. split; tc. Qed.

#[global]
Instance cmp_universe_instance_equiv R (hR : RelationClasses.Equivalence R)
  : RelationClasses.Equivalence (cmp_universe_instance R).
Proof.
  split.
  - intro. apply Forall2_same. reflexivity.
  - intros x y xy. eapply Forall2_sym, Forall2_impl; tea. now symmetry.
  - intros x y z xy yz. eapply Forall2_trans; tea. apply on_rel_trans. apply hR.
Qed.

#[global]
Instance cmp_global_instance_equiv Σ cmp_universe (hE : RelationClasses.Equivalence (cmp_universe )) gr napp
  : RelationClasses.Equivalence (cmp_global_instance Σ cmp_universe  gr napp).
Proof.
  split.
  - intro. apply cmp_global_instance_refl; typeclasses eauto.
  - intros x y xy. eapply cmp_global_instance_sym; auto; typeclasses eauto.
  - intros x y z xy yz. eapply cmp_global_instance_trans; eauto; typeclasses eauto.
Qed.

Lemma global_variance_napp_mon Σ gr {napp napp'} :
  napp <= napp' ->
  match global_variance Σ gr napp with
  | Variance v => global_variance Σ gr napp' = Variance v
  | AllEqual => True
  | AllIrrelevant => global_variance Σ gr napp' = AllIrrelevant
  end.
Proof.
  intros hnapp.
  rw /global_variance_gen.
  destruct gr => //=.
  - destruct lookup_inductive_gen as [[mdecl idec]|] => //=.
    destruct destArity as [[ctx s]|] => //=.
    elim: Nat.leb_spec => // cass.
    destruct ind_variance => //=.
    elim: Nat.leb_spec => //. lia.
  - destruct lookup_constructor_gen as [[[mdecl idecl] cdecl]|] => //=.
    elim: Nat.leb_spec => // cass.
    elim: Nat.leb_spec => //. lia.
Qed.

#[global]
Instance cmp_global_instance_impl_same_napp Σ cmp_universe cmp_universe'   gr napp :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  subrelation (cmp_global_instance Σ cmp_universe  gr napp) (cmp_global_instance Σ cmp_universe'  gr napp).
Proof.
  intros sub_conv subrel_term u u'.
  unfold cmp_global_instance_gen, cmp_opt_variance.
  destruct global_variance_gen as [| |v] => //.
  1: now apply cmp_universe_instance_impl.

  intros [H | H]; [left | right].
  1: eapply cmp_universe_instance_impl; tea.
  eapply cmp_universe_instance_variance_impl; eassumption.
Qed.

#[global]
Instance cmp_global_instance_impl Σ cmp_universe cmp_universe'   gr napp napp' :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  napp <= napp' ->
  subrelation (cmp_global_instance Σ cmp_universe  gr napp) (cmp_global_instance Σ cmp_universe'  gr napp').
Proof.
  intros sub_conv subrel_term lenapp u u'.
  unfold cmp_global_instance_gen.
  move: (global_variance_napp_mon Σ gr lenapp).
  destruct global_variance_gen as [| |v] => //.
  all: [> intros _ | intros ->; cbn ..]; auto.
  1: intro H; apply: cmp_instance_opt_variance; move: H => /=.
  - now apply cmp_universe_instance_impl.
  - intros [H | H]; [left | right].
    1: eapply cmp_universe_instance_impl; tea.
    eapply cmp_universe_instance_variance_impl; eassumption.
Qed.

Lemma global_variance_empty gr napp env : env.(declarations) = [] -> global_variance env gr napp = AllEqual.
Proof.
  destruct env; cbn => ->. destruct gr; auto.
Qed.

(** In the empty environment, instance comparison is pointwise: no
    declaration supplies variance information. *)

#[global]
Instance cmp_global_instance_empty_impl Σ cmp_universe cmp_universe'   gr napp napp' :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  subrelation (cmp_global_instance empty_global_env cmp_universe  gr napp) (cmp_global_instance Σ cmp_universe'  gr napp').
Proof.
  intros he t t'.
  unfold cmp_global_instance_gen.
  rw global_variance_empty //.
  intro H; apply: cmp_instance_opt_variance; move: H => /=.
  now apply cmp_universe_instance_impl.
Qed.

(** Carrying a spine across a change of relations: [ih] is the induction
    hypothesis [on_annot] hands out for the spine's three subterms, [h] the
    comparison to be transported. *)
Local Ltac spine_impl ih h :=
  eapply (All2_All_mix_left ih) in h;
  eapply All2_impl; [exact h|];
  intros ? ? [[hd [hc ha]] (hn & s1 & s2 & d1 & d2 & d3)];
  repeat split; eauto.

#[global]
Instance eq_term_upto_univ_impl Σ cmp_universe cmp_universe' cmp_sort cmp_sort'   napp napp' :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_sort ) (cmp_sort' ) ->
  RelationClasses.subrelation (cmp_sort ) (cmp_sort' ) ->
  napp <= napp' ->
  subrelation (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  napp) (eq_term_upto_univ_napp Σ cmp_universe' cmp_sort'  napp').
Proof.
  intros univ_sub_conv universe_subrel sort_sub_conv sort_subrel hnapp t t'.
  induction t in napp, napp', hnapp, universe_subrel, sort_subrel, t' |- * using term_forall_list_ind;
    try (inversion 1; subst; constructor;
         eauto using cmp_universe_instance_impl'; fail).
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
  (** Application annotations and arguments use count zero; the head uses
      the surrounding count plus one. *)
  - inversion 1; subst; constructor.
    1: assumption.
    1-2: now apply sort_sub_conv.
    1: eapply (IHt1   0 0); eauto.
    1: eapply (IHt2   0 0); eauto.
    1: eapply (IHt3   (S napp) (S napp'));
         [assumption|assumption|now apply le_n_S|assumption].
    1: eapply (IHt4   0 0); eauto.
  - inversion 1; subst; constructor.
    1: (eapply cmp_global_instance_impl; [..|eassumption]; auto).
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
  - inversion 1; subst; constructor.
    1: (eapply cmp_global_instance_impl; [..|eassumption]; auto).
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
  - inversion 1; subst; constructor.
    destruct X as (Xpar & Xind & Xctx & Xret).
    destruct X2 as (epar & eind & [esort] & [euinst] & ectx & eret).
    unfold eq_predicate in *.
    repeat split; eauto.
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
    1: eapply cmp_universe_instance_impl'; eauto.
    1: eauto.
    1: unfold eq_branches, eq_branch in *; solve_all.
  - inversion 1; subst; constructor.
    1: eapply cmp_universe_instance_impl'; eauto.
    3: eauto.
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
    1: eauto.
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
    cbn. intros x [? ?] y (?&?&[?]&[?]&[?]). repeat split; eauto.
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
    cbn. intros x [? ?] y (?&?&[?]&[?]&[?]). repeat split; eauto.
  - intros h; depelim h. depelim o; constructor; cbn in X; constructor; intuition eauto.
    solve_all.
Qed.

#[global]
Instance eq_term_upto_univ_empty_impl Σ cmp_universe cmp_universe' cmp_sort cmp_sort'   napp napp' :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_universe ) (cmp_universe' ) ->
  RelationClasses.subrelation (cmp_sort ) (cmp_sort' ) ->
  RelationClasses.subrelation (cmp_sort ) (cmp_sort' ) ->
  subrelation (eq_term_upto_univ_napp empty_global_env cmp_universe cmp_sort  napp) (eq_term_upto_univ_napp Σ cmp_universe' cmp_sort'  napp').
Proof.
  intros univ_sub_conv universe_subrel sort_sub_conv sort_subrel t t'.
  induction t in napp, napp', universe_subrel, sort_subrel, t' |- * using term_forall_list_ind;
    try (inversion 1; subst; constructor;
        eauto using cmp_universe_instance_impl'; fail).
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
  - inversion 1; subst; constructor.
    1: (eapply cmp_global_instance_empty_impl; [..|eassumption]; auto).
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
  - inversion 1; subst; constructor.
    1: (eapply cmp_global_instance_empty_impl; [..|eassumption]; auto).
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
  - inversion 1; subst; constructor.
    destruct X as (Xpar & Xind & Xctx & Xret).
    destruct X2 as (epar & eind & [esort] & [euinst] & ectx & eret).
    unfold eq_predicate in *.
    repeat split; eauto.
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
    1: eapply cmp_universe_instance_impl'; eauto.
    1: eauto.
    1: unfold eq_branches, eq_branch in *; solve_all.
  - inversion 1; subst; constructor.
    1: eapply cmp_universe_instance_impl'; eauto.
    3: eauto.
    1: (eapply All2_impl'; tea; eapply All_impl; eauto).
    1: eauto.
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
    cbn. intros x [? ?] y (?&?&[?]&[?]&[?]). repeat split; eauto.
  - inversion 1; subst; constructor.
    eapply All2_impl'; tea.
    eapply All_impl; eauto.
    cbn. intros x [? ?] y (?&?&[?]&[?]&[?]). repeat split; eauto.
  - inversion 1; subst; constructor. depelim X1; cbn in X; constructor; intuition eauto.
    solve_all.
Qed.

#[global]
Instance eq_term_upto_univ_leq Σ cmp_universe cmp_sort  napp napp' :
  RelationClasses.subrelation (cmp_universe ) (cmp_universe ) ->
  RelationClasses.subrelation (cmp_sort ) (cmp_sort ) ->
  napp <= napp' ->
  subrelation (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  napp) (eq_term_upto_univ_napp Σ cmp_universe cmp_sort  napp').
Proof.
  intros H. eapply eq_term_upto_univ_impl; exact _.
Qed.

#[global]
Hint Constructors PCUICConversion.All_decls_alpha : pcuic.

Local Ltac lih :=
  lazymatch goal with
  | ih : forall Rle v n k, eq_term_upto_univ_napp _ _ _  ?u _ -> _
    |- eq_term_upto_univ _ _ _ (lift _ _ ?u) _ =>
    eapply ih
  end.

Local Ltac sih :=
  lazymatch goal with
  | ih : forall Rle v n x y, _ -> eq_term_upto_univ _ _ _ ?u _ -> _ -> _
    |- eq_term_upto_univ _ _ _ (subst _ _ ?u) _ => eapply ih
  end.



(** ** Syntactic equality up to binder names *)

Definition upto_names := eq_term_upto_univ empty_global_env eq eq .

Infix "≡" := upto_names (at level 70).

Infix "≡'" := (eq_term_upto_univ empty_global_env eq eq ) (at level 70).
Abbreviation upto_names' := (eq_term_upto_univ empty_global_env eq eq ).

#[global]
Instance upto_names_ref : Reflexive upto_names.
Proof.
  eapply eq_term_upto_univ_refl; exact _.
Qed.

#[global]
Instance upto_names_sym : Symmetric upto_names.
Proof.
  eapply eq_term_upto_univ_sym; exact _.
Qed.

#[global]
Instance upto_names_trans : Transitive upto_names.
Proof.
  eapply eq_term_upto_univ_trans; exact _.
Qed.

(** Boolean comparisons and their reflection lemmas are in
    [Syntax/PCUICReflect.v]. *)

(** ** syntactic equality on contexts ** *)

Inductive rel_option {A B} (R : A -> B -> Type) : option A -> option B -> Type :=
| rel_some : forall a b, R a b -> rel_option R (Some a) (Some b)
| rel_none : rel_option R None None.

Derive Signature NoConfusion for rel_option.

(** Declaration equality here requires identical recorded sorts, matching
    [eq_context_upto] and [eq_decl_upto_names]. Types and optional bodies
    use the supplied universe and sort comparisons. *)
Definition eq_decl_upto_gen Σ cmp_universe cmp_sort  (d d' : context_decl) : Type :=
  eq_binder_annot d.(decl_name) d'.(decl_name) *
  (d.(decl_sort) = d'.(decl_sort)) *
  rel_option (eq_term_upto_univ Σ cmp_universe cmp_sort ) d.(decl_body) d'.(decl_body) *
  eq_term_upto_univ Σ cmp_universe cmp_sort  d.(decl_type) d'.(decl_type).


(* TODO perhaps should be def *)
Lemma All2_eq_context_upto Σ cmp_universe cmp_sort  :
  subrelation (All2 (eq_decl_upto_gen Σ cmp_universe cmp_sort )) (eq_context_upto Σ cmp_universe cmp_sort ).
Proof.
  intros Γ Δ h.
  induction h.
  - constructor.
  - destruct r as [[[h1 hs] h2] h3].
    destruct x as [na bo ty s], y as [na' bo' ty' s'].
    simpl in h1, hs, h2, h3. subst s'.
    destruct h2.
    + constructor ; eauto. constructor; auto.
    + constructor ; eauto. constructor; auto.
Qed.


Lemma eq_context_upto_refl Σ cmp_universe cmp_sort  :
  RelationClasses.Reflexive (cmp_universe ) ->
  RelationClasses.Reflexive (cmp_universe ) ->
  RelationClasses.Reflexive (cmp_sort ) ->
  RelationClasses.Reflexive (cmp_sort ) ->
  Reflexive (eq_context_upto Σ cmp_universe cmp_sort ).
Proof. exact _. Qed.

Lemma eq_context_upto_sym Σ cmp_universe cmp_sort  :
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_universe ) ->
  RelationClasses.Symmetric (cmp_sort ) ->
  RelationClasses.Symmetric (cmp_sort ) ->
  Symmetric (eq_context_upto Σ cmp_universe cmp_sort ).
Proof. exact _. Qed.

Lemma eq_context_upto_cat Σ cmp_universe cmp_sort  Γ Δ Γ' Δ' :
  eq_context_upto Σ cmp_universe cmp_sort  Γ Γ' ->
  eq_context_upto Σ cmp_universe cmp_sort  Δ Δ' ->
  eq_context_upto Σ cmp_universe cmp_sort  (Γ ,,, Δ) (Γ' ,,, Δ').
Proof. intros. eapply All2_fold_app; eauto. Qed.

Lemma eq_context_upto_rev Σ cmp_universe cmp_sort  Γ Δ :
  eq_context_upto Σ cmp_universe cmp_sort  Γ Δ ->
  eq_context_upto Σ cmp_universe cmp_sort  (rev Γ) (rev Δ).
Proof.
  induction 1.
  - constructor.
  - rw 2!rev_cons. eapply eq_context_upto_cat ; eauto.
    constructor ; eauto. constructor.
Qed.

#[global]
Hint Resolve All2_fold_nil : pcuic.


(** syntactic equality of binder annotations *)
Abbreviation eq_annots Γ Δ :=
  (Forall2 (fun na decl => eq_binder_annot na (decl_name decl)) Γ Δ).

#[global]
Instance Forall2_ext {A B} :
  Proper (pointwise_relation A (pointwise_relation B iff) ==> eq ==> eq ==> iff) (@Forall2 A B).
Proof.
  intros f g Hfg ?? -> ?? ->.
  split; intro; eapply Forall2_impl; tea; apply Hfg.
Qed.

Lemma eq_context_upto_names_map2_set_binder_name_eq nas Γ Δ :
  eq_context_upto_names Γ Δ ->
  map2 PCUICEnvironment.set_binder_name nas Γ =
  map2 PCUICEnvironment.set_binder_name nas Δ.
Proof.
  induction 1 in nas |- *; cbn; auto.
  destruct nas; cbn; auto.
  f_equal. destruct r; subst; unfold set_binder_name; f_equal.
  apply IHX.
Qed.

Lemma trans_eq_context_upto_names trans Γ Δ :
  eq_context_upto_names Γ Δ ->
  eq_context_upto_names (map (map_decl trans) Γ) (map (map_decl trans) Δ).
Proof.
  intro.
  eapply All2_map. solve_all.
  destruct X; cbn; subst; constructor; auto.
Qed.

Lemma eq_context_upto_names_fold (f : nat -> term -> term) Γ Δ :
  eq_context_upto_names Γ Δ ->
  eq_context_upto_names (fold_context_k f Γ) (fold_context_k f Δ).
Proof.
  induction 1.
  - cbn; auto.
  - rw !fold_context_k_snoc0 /=.
    constructor; auto.
    rw -(All2_length X).
    destruct r; now constructor.
Qed.
