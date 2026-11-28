(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool ssrfun Morphisms Setoid.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Primitive Universes.
From Equations.Prop Require Import Classes EqDecInstances.

Ltac Tauto.intuition_solver ::= auto with *.

From MetaRocq.Utils Require Import MRNoConfusion.

Module Type Term.

  Parameter Inline term : Type.

  (** The annotation of ONE application node.  With [tApp] annotated, an
      application spine is a list of annotated arguments rather than a list of
      terms, so [mkApps] takes a [list app_annot].  A spine is COMPUTED from
      the context it walks, by [app_spine] below, so the functor builds
      annotations as well as projecting, moving and testing them.  The node's
      codomain lives under one binder, which is why the two indexed operations
      take a de Bruijn depth rather than a plain function. *)
  Parameter Inline app_annot : Type.
  Parameter Inline mk_app_annot :
    aname -> Sort.t -> Sort.t -> term -> term -> term -> app_annot.
  Parameter Inline aa_arg : app_annot -> term.
  Parameter Inline map_annot_k : (nat -> term -> term) -> nat -> app_annot -> app_annot.
  Parameter Inline test_annot_k : (nat -> term -> bool) -> nat -> app_annot -> bool.
  Parameter Inline subst_instance_annot : UnivSubst app_annot.

  (** Fully annotated syntax: every node carries the data its type mentions.
      [tProd na sA sB A B] has type [tSort (sort_of_product sA sB)],
      [tLambda na sA sB A B t] has type [tProd na sA sB A B],
      [tLetIn na sA b A t T] has type [T {0 := b}],
      [tProj p u params c] projects out of a scrutinee whose type is
      [tInd p.(proj_ind) u (params ++ indices)].

      Inductive types and constructors are FULLY APPLIED: [tInd ind u args]
      carries the parameters and the indices of the type it denotes, so its
      type is the sort of the inductive, and a constructor node carries the
      parameters and its own arguments, so its type is a [tInd] node.  Those
      arguments are PLAIN terms and carry no annotation: the declaration
      supplies the telescope they run along, so the node's type is a function
      of the node without one.  Nothing applies such a node any further, which
      is what makes the representation of an inductive type unique. *)
  Parameter Inline tRel : nat -> term.
  Parameter Inline tSort : Sort.t -> term.
  (** The explicit universe lift [tUp s s' A] of a code [A : tSort s] to
      [tSort s'].  Positivity reads through it. *)
  Parameter Inline tUp : Sort.t -> Sort.t -> term -> term.
  (** The arity lift [tUpA T s' f] of a function [f] into the arity [T]
      to the same arity concluding at [tSort s'].  It is never a type, and
      positivity reads through it only so that its specification is total on
      untyped terms (TO_REVIEW note 101). *)
  Parameter Inline tUpA : term -> Sort.t -> term -> term.
  Parameter Inline tProd : aname -> Sort.t -> Sort.t -> term -> term -> term.
  Parameter Inline tLambda : aname -> Sort.t -> Sort.t -> term -> term -> term -> term.
  Parameter Inline tLetIn : aname -> Sort.t -> term -> term -> term -> term -> term.
  Parameter Inline tInd : inductive -> Instance.t -> list term -> term.
  Parameter Inline tConst : kername -> Instance.t -> term.
  Parameter Inline tProj : projection -> Instance.t -> list term -> Sort.t -> term -> term.
  Parameter Inline mkApps : term -> list app_annot -> term.

  Parameter Inline lift : nat -> nat -> term -> term.
  Parameter Inline subst : list term -> nat -> term -> term.
  Parameter Inline closedn : nat -> term -> bool.
  Parameter Inline noccur_between : nat -> nat -> term -> bool.
  (** [no_ind_occ kn t] tests that no inductive type and no constructor of the
      block named [kn] occurs in [t].  A fully applied [tInd] cannot be built
      by substituting a head into an application spine, so a constructor type
      refers to the block it belongs to by NAME and not by a de Bruijn index
      into a context of arities; positivity is stated with this test where it
      used to be stated with [noccur_between]. *)
  Parameter Inline no_ind_occ : kername -> term -> bool.
  (** [all_ind_occ P t] tests that every inductive type, constructor, case
      and projection name occurring in [t] satisfies [P]; [no_ind_occ kn] is
      the instance [P name := name <> kn]. *)
  Parameter Inline all_ind_occ : (kername -> bool) -> term -> bool.
  (** Occurrence of the variables [k..k+n-1] in the computational
      skeleton of a term: annotations are not inspected, as for
      [no_ind_occ]. *)
  Parameter Inline noccur_plain : nat -> nat -> term -> bool.
  Parameter Inline subst_instance_constr : UnivSubst term.

  Abbreviation lift0 n := (lift n 0).
End Term.

Module Type TermDecide (Import T : Term).
  #[export] Declare Instance term_eq_dec : EqDec term.
  #[export] Hint Extern 0 (ReflectEq term) => exact (@EqDec_ReflectEq term term_eq_dec) : typeclass_instances.
End TermDecide.

Module TermDecideReflectInstances (Import T : Term) (Import TDec : TermDecide T).
  #[export] Hint Extern 0 (ReflectEq term) => exact (@EqDec_ReflectEq term term_eq_dec) : typeclass_instances.
End TermDecideReflectInstances.

Module Retroknowledge.

  Record t := mk_retroknowledge {
    retro_int63 : option kername;
    retro_float64 : option kername;
    retro_string : option kername;
    retro_array : option kername;
    (** Lean's quotient interface is a family of constants whose types are
        fixed schemas (see [quot_type] in the [Environment] functor).  The
        schemas name the [Quot] type constant, the [Quot.mk] constant and
        the [Eq] inductive, so the environment records the three names, as
        Lean's kernel fixes them. *)
    retro_quot : option kername;
    retro_quot_mk : option kername;
    retro_eq : option kername;
  }.

  Definition empty := {| retro_int63 := None; retro_float64 := None; retro_string := None; retro_array := None;
                         retro_quot := None; retro_quot_mk := None; retro_eq := None |}.

  Definition extends (x y : t) :=
    option_extends x.(retro_int63) y.(retro_int63) /\
    option_extends x.(retro_float64) y.(retro_float64) /\
    option_extends x.(retro_string) y.(retro_string) /\
    option_extends x.(retro_array) y.(retro_array) /\
    option_extends x.(retro_quot) y.(retro_quot) /\
    option_extends x.(retro_quot_mk) y.(retro_quot_mk) /\
    option_extends x.(retro_eq) y.(retro_eq).
  Existing Class extends.

  Definition extendsb (x y : t) :=
    option_extendsb x.(retro_int63) y.(retro_int63) &&
    option_extendsb x.(retro_float64) y.(retro_float64) &&
    option_extendsb x.(retro_string) y.(retro_string) &&
    option_extendsb x.(retro_array) y.(retro_array) &&
    option_extendsb x.(retro_quot) y.(retro_quot) &&
    option_extendsb x.(retro_quot_mk) y.(retro_quot_mk) &&
    option_extendsb x.(retro_eq) y.(retro_eq).

  Lemma extendsT x y : reflect (extends x y) (extendsb x y).
  Proof.
    rw /extends/extendsb; do 7 case: option_extendsT; cbn; constructor; intuition auto.
  Qed.

  Lemma extends_spec x y : extendsb x y <-> extends x y.
  Proof.
    rw /extends/extendsb -!option_extends_spec /is_true !Bool.andb_true_iff //=.
    intuition auto.
  Qed.

  #[global] Instance extends_refl x : extends x x.
  Proof.
    repeat split; apply option_extends_refl.
  Qed.

  #[global] Instance extends_trans : RelationClasses.Transitive Retroknowledge.extends.
  Proof.
    intros x y z [? [? [? [? [? []]]]]] [? [? [? [? [? []]]]]]; repeat split; cbn; now etransitivity; tea.
  Qed.

  #[export,program] Instance reflect_t : ReflectEq t := {
      eqb x y := (x.(retro_int63) == y.(retro_int63)) &&
                 (x.(retro_float64) == y.(retro_float64)) &&
                 (x.(retro_string) == y.(retro_string)) &&
                 (x.(retro_array) == y.(retro_array)) &&
                 (x.(retro_quot) == y.(retro_quot)) &&
                 (x.(retro_quot_mk) == y.(retro_quot_mk)) &&
                 (x.(retro_eq) == y.(retro_eq))
    }.
  Next Obligation.
    do 7 case: eqb_spec; destruct x, y; cbn; intros; subst; constructor; congruence.
  Qed.

  (** This operation is asymmetric; it perfers the first argument when the arguments are incompatible, but otherwise takes the join *)
  Definition merge (r1 r2 : t) : t
    := {| retro_int63 := match r1.(retro_int63) with Some v => Some v | None => r2.(retro_int63) end
       ; retro_float64 := match r1.(retro_float64) with Some v => Some v | None => r2.(retro_float64) end
       ; retro_string := match r1.(retro_string) with Some v => Some v | None => r2.(retro_string) end
       ; retro_array := match r1.(retro_array) with Some v => Some v | None => r2.(retro_array) end
       ; retro_quot := match r1.(retro_quot) with Some v => Some v | None => r2.(retro_quot) end
       ; retro_quot_mk := match r1.(retro_quot_mk) with Some v => Some v | None => r2.(retro_quot_mk) end
       ; retro_eq := match r1.(retro_eq) with Some v => Some v | None => r2.(retro_eq) end
        |}.

  Lemma extends_l_merge r1 r2
    : extends r1 (merge r1 r2).
  Proof.
    rw /extends/merge; destruct r1, r2; cbn; repeat destruct ?; subst;
      repeat constructor; clear; destruct_head' option; constructor.
  Qed.

  Lemma extends_merge_idempotent r1 r2
    : extends r1 r2 -> merge r1 r2 = r2.
  Proof.
    rw /extends/merge; destruct r1, r2; cbn.
    intro; rdest; destruct_head' (@option_extends); reflexivity.
  Qed.

  Definition compatible (x y : t) : bool
    := match x.(retro_int63), y.(retro_int63) with Some x, Some y => x == y | _, _ => true end
       && match x.(retro_float64), y.(retro_float64) with Some x, Some y => x == y | _, _ => true end
       && match x.(retro_string), y.(retro_string) with Some x, Some y => x == y | _, _ => true end
       && match x.(retro_array), y.(retro_array) with Some x, Some y => x == y | _, _ => true end
       && match x.(retro_quot), y.(retro_quot) with Some x, Some y => x == y | _, _ => true end
       && match x.(retro_quot_mk), y.(retro_quot_mk) with Some x, Some y => x == y | _, _ => true end
       && match x.(retro_eq), y.(retro_eq) with Some x, Some y => x == y | _, _ => true end.

  Local Lemma option_extends_merge {A} `{ReflectEq A} (x y : option A) :
    (match x, y with Some a, Some b => a == b | _, _ => true end) ->
    option_extends y (match x with Some a => Some a | None => y end).
  Proof.
    destruct x as [a|], y as [b|]; cbn; try (intros _; constructor).
    intro equal. apply eqb_eq in equal. subst b. constructor.
  Qed.

  Lemma extends_r_merge r1 r2
    : compatible r1 r2 -> extends r2 (merge r1 r2).
  Proof.
    rw /extends/merge/compatible /is_true !Bool.andb_true_iff.
    intros [[[[[[h0 h1] h2] h3] h4] h5] h6].
    repeat split; cbn; first
      [ exact (option_extends_merge _ _ h0)
      | exact (option_extends_merge _ _ h1)
      | exact (option_extends_merge _ _ h2)
      | exact (option_extends_merge _ _ h3)
      | exact (option_extends_merge _ _ h4)
      | exact (option_extends_merge _ _ h5)
      | exact (option_extends_merge _ _ h6) ].
  Qed.

End Retroknowledge.
Export (hints) Retroknowledge.

(** Lean's quotient types are not an inductive type but four constants with
    no body and a fixed type each, plus one reduction on [Quot.lift] and
    [Quot.ind] applied to [Quot.mk].  A constant declares which of the four it
    is; ordinary constants carry [None].  The kind, not the name, is what the
    conversion rules and the well-formedness of the declaration key on. *)
Local Unset Allow StrictProp.

Inductive quot_kind := QuotType | QuotMk | QuotLift | QuotInd.
Derive NoConfusion for quot_kind.
Definition quot_kind_eqdec (x y : quot_kind) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
#[global] Instance quot_kind_EqDec : Classes.EqDec quot_kind := quot_kind_eqdec.
#[global] Instance reflect_quot_kind : ReflectEq quot_kind := EqDec_ReflectEq quot_kind.

#[warning="-masking-absolute-name"] Module Environment (T : Term).

  Import T.
  #[global] Existing Instance subst_instance_constr.

  Definition judgment := judgment_ Sort.t term.

  (** ** Declarations *)
  Abbreviation context_decl := (context_decl Sort.t term).
  Abbreviation mfixpoint := (mfixpoint Sort.t term).

  (** Local (de Bruijn) variable binding *)

  (** [s] is the sort of the declared type [A].  Annotated binder nodes record
      it, so a declaration has to carry it. *)
  Definition vass x s A : context_decl :=
    {| decl_name := x ; decl_body := None ; decl_type := A ; decl_sort := s |}.

  (** Local (de Bruijn) let-binding *)

  Definition vdef x s t A : context_decl :=
    {| decl_name := x ; decl_body := Some t ; decl_type := A ; decl_sort := s |}.

  (** Local (de Bruijn) context *)

  Definition context := list context_decl.
  Definition mark_context := list relevance.
  Definition marks_of_context : context -> mark_context := fun l => List.map (fun d => d.(decl_name).(binder_relevance)) l.

  (** Last declaration first *)

  Definition lift_decl n k (d : context_decl) := (map_decl (lift n k) d).

  Definition lift_context n k (Γ : context) : context :=
    fold_context_k (fun k' => lift n (k' + k)) Γ.

  Lemma lift_context_alt n k Γ :
    lift_context n k Γ =
    mapi (fun k' d => lift_decl n (Nat.pred #|Γ| - k' + k) d) Γ.
  Proof.
    unfold lift_context. apply: fold_context_k_alt.
  Qed.

  Lemma lift_context_length n k Γ : #|lift_context n k Γ| = #|Γ|.
  Proof. now rw /lift_context; len. Qed.
  #[global] Hint Rewrite lift_context_length : len.

  Definition subst_context s k (Γ : context) : context :=
    fold_context_k (fun k' => subst s (k' + k)) Γ.

  Definition subst_decl s k (d : context_decl) := map_decl (subst s k) d.

  Lemma subst_context_length s n Γ : #|subst_context s n Γ| = #|Γ|.
  Proof. now rw /subst_context; len. Qed.
  #[global] Hint Rewrite subst_context_length : len.

  Lemma subst_context_nil s n : subst_context s n [] = [].
  Proof. reflexivity. Qed.

  Lemma subst_context_alt s k Γ :
    subst_context s k Γ =
    mapi (fun k' d => subst_decl s (Nat.pred #|Γ| - k' + k) d) Γ.
  Proof.
    unfold subst_context, fold_context_k. rw rev_mapi. rw List.rev_involutive.
    apply mapi_ext. intros. f_equal. now rw List.length_rev.
  Qed.

  Lemma subst_context_snoc s k Γ d : subst_context s k (d :: Γ) = subst_context s k Γ ,, subst_decl s (#|Γ| + k) d.
  Proof.
    now rw /subst_context fold_context_k_snoc0.
  Qed.

  Definition subst_telescope s k (Γ : context) : context :=
    mapi (fun k' decl => map_decl (subst s (k' + k)) decl) Γ.

  (** A declaration's sort moves under a universe instance too, so this is
      [map_decl_su] and not [map_decl]. *)
  Global Instance subst_instance_decl : UnivSubst context_decl
    := fun u => map_decl_su (subst_instance u) (subst_instance u).

  Global Instance subst_instance_context : UnivSubst context
    := fun u => map_context_su (subst_instance u) (subst_instance u).

  Lemma subst_instance_length u (ctx : context)
    : #|subst_instance u ctx| = #|ctx|.
  Proof. unfold subst_instance, subst_instance_context, map_context. now rw length_map. Qed.
  #[global] Hint Rewrite subst_instance_length : len.

  Definition set_binder_name (na : aname) (x : context_decl) : context_decl :=
    {| decl_name := na;
       decl_body := decl_body x;
       decl_type := decl_type x;
       decl_sort := decl_sort x |}.

  (** Count the number of assumptions in a context (i.e. declarations that do not
      contain a body). *)
  Fixpoint context_assumptions (Γ : context) : nat :=
    match Γ with
    | [] => 0
    | d :: Γ =>
      match d.(decl_body) with
      | Some _ => context_assumptions Γ
      | None => S (context_assumptions Γ)
      end
    end.

  Fixpoint is_assumption_context (Γ : context) :=
    match Γ with
    | [] => true
    | d :: Γ =>
      match d.(decl_body) with
      | Some _ => false
      | None => is_assumption_context Γ
      end
    end.

  (** Smashing a context produces an assumption context. *)

  Fixpoint smash_context (Γ Γ' : context) : context :=
    match Γ' with
    | {| decl_body := Some b |} :: Γ' => smash_context (subst_context [b] 0 Γ) Γ'
    | {| decl_body := None |} as d :: Γ' => smash_context (Γ ++ [d]) Γ'
    | [] => Γ
    end.

  Lemma smash_context_length Γ Γ' : #|smash_context Γ Γ'| = #|Γ| + context_assumptions Γ'.
  Proof.
    induction Γ' as [|[na [body|] ty ?] tl] in Γ |- *; cbn; eauto.
    - now rw IHtl subst_context_length.
    - rw IHtl length_app. simpl. lia.
  Qed.
  #[global] Hint Rewrite smash_context_length : len.

  (* Smashing a context Γ with Δ depending on it is the same as smashing Γ
    and substituting all references to Γ in Δ by the expansions of let bindings. *)

  Lemma smash_context_app Δ Γ Γ' :
    smash_context Δ (Γ ++ Γ') = smash_context (smash_context Δ Γ) Γ'.
  Proof.
    revert Δ; induction Γ as [|[na [b|] ty]]; intros Δ; simpl; auto.
  Qed.

  Fixpoint extended_subst (Γ : context) (n : nat)
  (* Δ, smash_context Γ, n |- extended_subst Γ n : Γ *) :=
  match Γ with
  | nil => nil
  | cons d vs =>
    match decl_body d with
    | Some b =>
      (* Δ , vs |- b *)
      let s := extended_subst vs n in
      (* Δ , smash_context vs , n |- s : vs *)
      let b' := lift (context_assumptions vs + n) #|s| b in
      (* Δ, smash_context vs, n , vs |- b' *)
      let b' := subst s 0 b' in
      (* Δ, smash_context vs , n |- b' *)
      b' :: s
    | None => tRel n :: extended_subst vs (S n)
    end
  end.

  Lemma extended_subst_length Γ n : #|extended_subst Γ n| = #|Γ|.
  Proof.
    induction Γ in n |- *; simpl; auto.
    now destruct a as [? [?|] ? ?] => /=; simpl; rw IHΓ.
  Qed.
  #[global] Hint Rewrite extended_subst_length : len.

  Definition expand_lets_k Γ k t :=
    (subst (extended_subst Γ 0) k (lift (context_assumptions Γ) (k + #|Γ|) t)).

  Definition expand_lets Γ t := expand_lets_k Γ 0 t.

  Definition expand_lets_k_ctx Γ k Δ :=
    (subst_context (extended_subst Γ 0) k (lift_context (context_assumptions Γ) (k + #|Γ|) Δ)).

  Definition expand_lets_ctx Γ Δ := expand_lets_k_ctx Γ 0 Δ.

  Lemma expand_lets_k_ctx_length Γ k Δ : #|expand_lets_k_ctx Γ k Δ| = #|Δ|.
  Proof. now rw /expand_lets_k_ctx; len. Qed.
  #[global] Hint Rewrite expand_lets_k_ctx_length : len.

  Lemma expand_lets_ctx_length Γ Δ : #|expand_lets_ctx Γ Δ| = #|Δ|.
  Proof. now rw /expand_lets_ctx; len. Qed.
  #[global] Hint Rewrite expand_lets_ctx_length : len.

  Definition fix_context (m : mfixpoint) : context :=
    List.rev (mapi (fun i d => vass d.(dname) d.(dsort) (lift i 0 d.(dtype))) m).

  (** *** Environments *)

  (** Data associated to a single inductive constructor. *)
  Record constructor_body := {
    (** Constructor name, without the module path. *)
    cstr_name : ident;
    (** Arguments of the constructor, which can depend on the parameters of the
        inductive : `ind_params |- cstr_args`.  An occurrence of one of the
        inductives of the same block is a [tInd] node naming it, not a variable
        of a context of arities, because a fully applied [tInd] carries its own
        arguments. *)
    cstr_args : context;
    (** Indices of the constructor, which can depend on the parameters of the
        inductive and the constructor arguments :
        `ind_params ,,, cstr_args |- cstr_indices`.  They are the arguments of
        the [tInd] node the constructor's type concludes at, and so plain
        terms. *)
    cstr_indices : list term;
    (** Full type of the constructor, a CLOSED term.  This should be equal to
        `forall ind_params cstr_args, I ind_params cstr_indices`, where `I` is
        the [tInd] node of the inductive this constructor belongs to. *)
    cstr_type : term;
    (** Number of arguments of the constructor, _without_ let-in arguments and _without_ parameters.
        This should be equal to `context_assumptions cstr_args`. *)
    cstr_arity : nat;
  }.

  (** Data associated to a primitive projection. *)
  Record projection_body := {
    (** Projection name, without the module path. *)
    proj_name : ident;
    (** Relevance of the projection. *)
    proj_relevance : relevance;
    (** Type of the projection, wich can depend on the parameters of the inductive
        and on the object we are projecting from : `ind_params ,,, x |- proj_type`. *)
    proj_type : term;
    (** Sort of [proj_type].  An annotated [tProj] records it, and [type_Proj]
        speaks about it. *)
    proj_sort : Sort.t;
  }.

  (** A constructor's data lives under the parameters alone: the inductives of
      its own block are named rather than bound, so there is no context of
      arities to skip over. *)
  Definition map_constructor_body npars f c :=
    {| cstr_name := c.(cstr_name);
       cstr_args := fold_context_k (fun x => f (x + npars)) c.(cstr_args);
       cstr_indices := map (f (npars + #|c.(cstr_args)|)) c.(cstr_indices);
       cstr_type := f 0 c.(cstr_type);
       cstr_arity := c.(cstr_arity) |}.

  (** Here npars should be the `context_assumptions` of the parameters context. *)
  Definition map_projection_body npars f c :=
    {| proj_name := c.(proj_name);
       proj_relevance := c.(proj_relevance);
       proj_type := f (S npars) c.(proj_type);
       proj_sort := c.(proj_sort)
    |}.

  (** Data associated to a single inductive in a mutual inductive block. *)
  Record one_inductive_body := {
    (** Name of the inductive, without the module path. *)
    ind_name : ident;
    (** Indices of the inductive, which can depend on the parameters :
        `ind_params |- ind_indices`. *)
    ind_indices : context;
    (** Sort of the inductive. *)
    ind_sort : Sort.t;
    (** Full type of the inductive. This should be equal to
        `forall ind_params ind_indices, tSort ind_sort` *)
    ind_type : term;
    (** Sort of [ind_type].  It is [it_sort_of_prod] of the parameters and the
        indices over [Sort.super ind_sort], which a declaration built out of
        [ind_type] alone cannot recover, so the record carries it. *)
    ind_type_sort : Sort.t;
    (** Completed elimination metadata; [None] marks a temporary arity view. *)
    ind_kelim : option allowed_eliminations;
    (** Constructors of the inductive. Order is important. *)
    ind_ctors : list constructor_body;
    (** Names and types of primitive projections, if any. *)
    ind_projs : list projection_body;
    (** Relevance of the inductive. *)
    ind_relevance : relevance }.

  Definition map_one_inductive_body npars f m :=
    match m with
    | Build_one_inductive_body ind_name ind_indices ind_sort
        ind_type ind_type_sort ind_kelim ind_ctors ind_projs ind_relevance =>
      Build_one_inductive_body
         ind_name (fold_context_k (fun x => f (npars + x)) ind_indices) ind_sort
                  (f 0 ind_type) ind_type_sort
                  ind_kelim (map (map_constructor_body npars f) ind_ctors)
                  (map (map_projection_body npars f) ind_projs) ind_relevance
    end.

  (** Data associated to a block of mutually inductive types. *)
  Record mutual_inductive_body := {
    (** Whether the block is inductive, coinductive or non-recursive (Records). *)
    ind_finite : recursivity_kind;
    (** Number of parameters (including non-uniform ones), _without_ counting let-in parameters.
        This should be equal to `context_assumptions ind_params`. *)
    ind_npars : nat;
    (** Certified prefix of recursively uniform parameter assumptions. *)
    ind_npars_rec : nat;
    (** Context of parameters (including non-uniform ones), _with_ let-in parameters. *)
    ind_params : context;
    (** Components of the mutual inductive block. Order is important. *)
    ind_bodies : list one_inductive_body ;
    (** Whether the mutual inductive is universe monomorphic or universe polymorphic,
        and information about the local universes if polymorphic. *)
    ind_universes : universes_decl;
    (** Variance information. `None` when non-cumulative. *)
    ind_variance : option (list Universes.Variance.t) }.

  (** Data associated to a constant (definition, lemma or axiom). *)
  Record constant_body := {
    (** Type of the constant. *)
    cst_type : term;
    (** Body of the constant. For axioms this is [None]. *)
    cst_body : option term;
    (** Whether the constant is universe monomorphic or polymorphic, and if polymorphic
        information about its local universes. *)
    cst_universes : universes_decl;
    (** Proof relevance of this constant. *)
    cst_relevance : relevance;
    (** Which of Lean's quotient constants this is, if any.  Such a constant
        has no body and the type [quot_type] prescribes for its kind. *)
    cst_quot : option quot_kind;
    (** Definition dependency height, used only to choose delta-unfolding order.
        Opaque constants have height zero. The hint never changes conversion. *)
    cst_height : nat;
    (** Abbreviations are unfolded before ordinary definitions. Scheduling only. *)
    cst_abbrev : bool;
    (** Opaque in the source: a Rocq [Qed] constant, a Lean theorem or a Lean
        [opaque] declaration.  Recorded so that it round-trips; it never
        changes typing or conversion. *)
    cst_opaque : bool }.

  Definition map_constant_body f decl :=
    {| cst_type := f decl.(cst_type);
       cst_body := option_map f decl.(cst_body);
       cst_universes := decl.(cst_universes);
       cst_relevance := decl.(cst_relevance);
       cst_quot := decl.(cst_quot) ; cst_height := decl.(cst_height); cst_abbrev := decl.(cst_abbrev); cst_opaque := decl.(cst_opaque)  |}.

  (** The constants whose body a sealing step may drop once checked: opaque in
      the source, no quotient constant, and with a body.  Primitive constants
      are bodiless, so they never qualify.  Only a definition: nothing drops
      bodies yet. *)
  Definition sealable_constant (c : constant_body) : bool :=
    c.(cst_opaque) && match c.(cst_quot) with None => true | Some _ => false end
      && match c.(cst_body) with Some _ => true | None => false end.

  Lemma sealable_constant_map f c : sealable_constant (map_constant_body f c) = sealable_constant c.
  Proof. destruct c as [? []]; reflexivity. Qed.

  Lemma map_cst_type f decl :
    f (cst_type decl) = cst_type (map_constant_body f decl).
  Proof. destruct decl; reflexivity. Qed.

  Lemma map_cst_body f decl :
    option_map f (cst_body decl) = cst_body (map_constant_body f decl).
  Proof. destruct decl; reflexivity. Qed.

  (** ** The schemas of Lean's quotient constants

      Lean's kernel fixes the types of its four quotient constants once [Eq]
      is declared:
<<
      Quot      : {α : Sort u} → (α → α → Prop) → Sort u
      Quot.mk   : {α} → (r : α → α → Prop) → α → Quot r
      Quot.lift : {α} {r} {β : Sort v} (f : α → β) →
                  (∀ a b, r a b → f a = f b) → Quot r → β
      Quot.ind  : {α} {r} {β : Quot r → Prop} → (∀ a, β (Quot.mk r a)) → ∀ q, β q
>>
      [Sort u] and [Sort v] are the constant's first and second polymorphic
      levels.  Lean's [Prop] is proof irrelevant, so it is [SProp] here, and
      [Eq] must live there.  The syntax is fully annotated, so every binder
      and every application node spells out its sorts, its domain and its
      codomain; the sorts are written with the operations typing uses, so the
      schema is a type exactly when [Quot], [Quot.mk] and [Eq] have the
      expected types.  The schemas take the three names as arguments. *)
  Section QuotSchema.
    Context (quot quot_mk eq : kername).

    (* The two levels, their sorts and the sort of [Prop]. *)
    Let lu := Universe.make (LevelExpr.make (Level.lvar 0)).
    Let lv := Universe.make (LevelExpr.make (Level.lvar 1)).
    Let su := sType lu.
    Let sv := sType lv.
    Let sP : Sort.t := sSProp.

    Let bn (s : ident) (r : relevance) : aname :=
      {| binder_name := nNamed s; binder_relevance := r |}.
    Let nα := bn "α" Relevant.
    Let nr := bn "r" Relevant.
    Let na := bn "a" Relevant.
    Let nb := bn "b" Relevant.
    Let nβ := bn "β" Relevant.
    Let nf := bn "f" Relevant.
    Let nh := bn "h" Irrelevant.
    Let nq := bn "q" Relevant.
    Let nmk := bn "mk" Irrelevant.

    (* [α → Prop] and [α → α → Prop], with [α] at index [k], and their sorts. *)
    Let s_ap := Sort.sort_of_product su (Sort.super sP).
    Let s_r := Sort.sort_of_product su s_ap.
    Let ap_ty k := tProd nb su (Sort.super sP) (tRel k) (tSort sP).
    Let rel_ty k := tProd na su s_ap (tRel k) (ap_ty (S k)).

    (* [r a b], with [α], [r], [a] and [b] at the given indices. *)
    Let rel_app kα kr ka kb :=
      mkApps (tRel kr)
        [mk_app_annot na su s_ap (tRel kα) (ap_ty (S kα)) (tRel ka);
         mk_app_annot nb su (Sort.super sP) (tRel kα) (tSort sP) (tRel kb)].

    (* The type of [Quot] and its tail under [α]. *)
    Let s_Q := Sort.sort_of_product s_r (Sort.super su).
    Let quot_tail := tProd nr s_r (Sort.super su) (rel_ty 0) (tSort su).
    Let quot_ty := tProd nα (Sort.super su) s_Q (tSort su) quot_tail.

    (* [Quot r], with [α] and [r] at the given indices. *)
    Let quot_app kα kr :=
      mkApps (tConst quot [lu])
        [mk_app_annot nα (Sort.super su) s_Q (tSort su) quot_tail (tRel kα);
         mk_app_annot nr s_r (Sort.super su) (rel_ty kα) (tSort su) (tRel kr)].

    (* The type of [Quot.mk] and its tail under [α]. *)
    Let s_mk2 := Sort.sort_of_product su su.
    Let s_mk := Sort.sort_of_product s_r s_mk2.
    Let mk_tail := tProd nr s_r s_mk2 (rel_ty 0) (tProd na su su (tRel 1) (quot_app 2 1)).
    Let mk_ty := tProd nα (Sort.super su) s_mk (tSort su) mk_tail.

    (* [Quot.mk r a], with [α], [r] and [a] at the given indices. *)
    Let mk_app kα kr ka :=
      mkApps (tConst quot_mk [lu])
        [mk_app_annot nα (Sort.super su) s_mk (tSort su) mk_tail (tRel kα);
         mk_app_annot nr s_r s_mk2 (rel_ty kα)
           (tProd na su su (tRel (S kα)) (quot_app (S (S kα)) 1)) (tRel kr);
         mk_app_annot na su su (tRel kα) (quot_app (S kα) (S kr)) (tRel ka)].

    (* [α → β] and [f a], with [α], [β], [f] and [a] at the given indices. *)
    Let s_f := Sort.sort_of_product su sv.
    Let fun_ty kα kβ := tProd na su sv (tRel kα) (tRel (S kβ)).
    Let fun_app kα kβ kf ka :=
      mkApps (tRel kf) [mk_app_annot na su sv (tRel kα) (tRel (S kβ)) (tRel ka)].

    (* [∀ a b, r a b → f a = f b] under [α], [r], [β] and [f]. *)
    Let respect_ty :=
      tProd na su sP (tRel 3)
        (tProd nb su sP (tRel 4)
          (tProd nh sP sP (rel_app 5 4 1 0)
            (tInd (mkInd eq 0) [lv] [tRel 4; fun_app 6 4 3 2; fun_app 6 4 3 1]))).

    (* The type of [Quot.lift].  Each [s_Li] is the sort of the codomain of
       the [i]th binder, the product of the next binder's domain sort with its
       codomain sort, as [type_Prod] computes it. *)
    Let s_L5 := Sort.sort_of_product su sv.
    Let s_L4 := Sort.sort_of_product sP s_L5.
    Let s_L3 := Sort.sort_of_product s_f s_L4.
    Let s_L2 := Sort.sort_of_product (Sort.super sv) s_L3.
    Let s_L1 := Sort.sort_of_product s_r s_L2.
    Let lift_ty :=
      tProd nα (Sort.super su) s_L1 (tSort su)
        (tProd nr s_r s_L2 (rel_ty 0)
          (tProd nβ (Sort.super sv) s_L3 (tSort sv)
            (tProd nf s_f s_L4 (fun_ty 2 0)
              (tProd nh sP s_L5 respect_ty
                (tProd nq su sv (quot_app 4 3) (tRel 3)))))).

    (* The type of [Quot.ind]: [β (Quot.mk r a)] and [β q] are application
       nodes whose function is a variable of type [Quot r → Prop]. *)
    Let s_β := Sort.sort_of_product su (Sort.super sP).
    Let motive_ty kα kr := tProd nq su (Sort.super sP) (quot_app kα kr) (tSort sP).
    Let motive_app kα kr kβ arg :=
      mkApps (tRel kβ) [mk_app_annot nq su (Sort.super sP) (quot_app kα kr) (tSort sP) arg].
    Let s_I4 := Sort.sort_of_product su sP.
    Let s_I3 := Sort.sort_of_product su sP.
    Let s_I2 := Sort.sort_of_product s_I4 s_I3.
    Let s_I1 := Sort.sort_of_product s_β s_I2.
    Let s_I0 := Sort.sort_of_product s_r s_I1.
    Let ind_ty :=
      tProd nα (Sort.super su) s_I0 (tSort su)
        (tProd nr s_r s_I1 (rel_ty 0)
          (tProd nβ s_β s_I2 (motive_ty 1 0)
            (tProd nmk sP s_I3 (tProd na su s_I4 (tRel 2) (motive_app 3 2 1 (mk_app 3 2 0)))
              (tProd nq su sP (quot_app 3 2) (motive_app 4 3 2 (tRel 0)))))).

    Definition quot_type (k : quot_kind) : term :=
      match k with
      | QuotType => quot_ty
      | QuotMk => mk_ty
      | QuotLift => lift_ty
      | QuotInd => ind_ty
      end.
  End QuotSchema.

  (** The number of polymorphic levels of each quotient constant. *)
  Definition quot_nlevels (k : quot_kind) : nat :=
    match k with QuotLift => 2 | _ => 1 end.

  (** The schema of a quotient constant in an environment, which must record
      the three names the schema refers to. *)
  Definition quot_schema (retro : Retroknowledge.t) (k : quot_kind) : option term :=
    match retro.(Retroknowledge.retro_quot), retro.(Retroknowledge.retro_quot_mk),
          retro.(Retroknowledge.retro_eq) with
    | Some quot, Some quot_mk, Some eq => Some (quot_type quot quot_mk eq k)
    | _, _, _ => None
    end.

  Lemma quot_schema_extends retro retro' k t :
    Retroknowledge.extends retro retro' ->
    quot_schema retro k = Some t -> quot_schema retro' k = Some t.
  Proof.
    rw /quot_schema => -[_ [_ [_ [_ [hq [hm he]]]]]].
    destruct hq => //; destruct hm => //; destruct he => //.
  Qed.

  (** A quotient constant is polymorphic in exactly the levels its schema
      mentions, with no constraints between them, as in Lean. *)
  Definition quot_universes (k : quot_kind) (univs : universes_decl) : Prop :=
    match univs with
    | Monomorphic_ctx => False
    | Polymorphic_ctx ctx =>
      #|fst ctx| = quot_nlevels k /\ UnivConstraintSet.Empty (snd ctx)
    end.

  (** The decision of [quot_universes]. *)
  Definition quot_universesb (k : quot_kind) (univs : universes_decl) : bool :=
    match univs with
    | Monomorphic_ctx => false
    | Polymorphic_ctx ctx =>
      Nat.eqb #|fst ctx| (quot_nlevels k) && UnivConstraintSet.is_empty (snd ctx)
    end.

  Lemma quot_universesb_spec k univs :
    quot_universesb k univs = true <-> quot_universes k univs.
  Proof.
    destruct univs as [|ctx]; cbn.
    { split; [intros h; exact (Bool.diff_false_true h)|intros []]. }
    rw Bool.andb_true_iff. split.
    - intros [len empty]. split; [now apply Nat.eqb_eq|]. now apply UnivConstraintSet.is_empty_spec.
    - intros [len empty]. split; [now apply Nat.eqb_eq|]. now apply UnivConstraintSet.is_empty_spec.
  Qed.

  (** A global declaration is a definition, lemma, axiom or mutual inductive. *)
  Inductive global_decl :=
  | ConstantDecl : constant_body -> global_decl
  | InductiveDecl : mutual_inductive_body -> global_decl.
  Derive NoConfusion for global_decl.

  Definition global_declarations := list (kername * global_decl).

  Record global_env := mk_global_env
    { universes : ContextSet.t;
      declarations : global_declarations;
      retroknowledge : Retroknowledge.t }.

  Coercion universes : global_env >-> ContextSet.t.

  Definition empty_global_env :=
    {| universes := ContextSet.empty;
       declarations := [];
       retroknowledge := Retroknowledge.empty |}.

  Definition add_global_decl Σ decl :=
    {| universes := Σ.(universes);
       declarations := decl :: Σ.(declarations);
       retroknowledge := Σ.(retroknowledge) |}.

  Lemma eta_global_env Σ : Σ = {| universes := Σ.(universes); declarations := Σ.(declarations);
    retroknowledge := Σ.(retroknowledge) |}.
  Proof. now destruct Σ. Qed.

  Definition set_declarations Σ decls :=
    {| universes := Σ.(universes);
       declarations := decls;
       retroknowledge := Σ.(retroknowledge) |}.

  Fixpoint lookup_global (Σ : global_declarations) (kn : kername) : option global_decl :=
    match Σ with
    | nil => None
    | d :: tl =>
      if kn == d.1 then Some d.2
      else lookup_global tl kn
    end.

  Definition lookup_env (Σ : global_env) (kn : kername) := lookup_global Σ.(declarations) kn.

  (* version for possibly duplicative environments *)
  Fixpoint lookup_globals (Σ : global_declarations) (kn : kername) : list global_decl :=
    match Σ with
    | nil => nil
    | d :: tl =>
        let tl := lookup_globals tl kn in
        if kn == d.1 then d.2 :: tl else tl
    end.

  Definition lookup_envs (Σ : global_env) (kn : kername) := lookup_globals Σ.(declarations) kn.

  (** Environment extension varies in declaration order and universe strictness. *)
  Variant environment_extension (universes : Prop) (decls : Type) (retro : Prop) : Type :=
    make_environment_extension of universes & decls & retro.

  Abbreviation extends_decls_part_globals Σ Σ'
    := (forall c, { decls | lookup_globals Σ' c = decls ++ lookup_globals Σ c })
         (only parsing).
  Abbreviation strictly_extends_decls_part_globals Σ Σ'
    := ({ Σ'' | Σ' = Σ'' ++ Σ })
         (only parsing).
  Abbreviation extends_decls_part Σ Σ'
    := (extends_decls_part_globals Σ.(declarations) Σ'.(declarations))
         (only parsing).
  Abbreviation strictly_extends_decls_part Σ Σ'
    := (strictly_extends_decls_part_globals Σ.(declarations) Σ'.(declarations))
         (only parsing).
  Definition extends (Σ Σ' : global_env) :=
    environment_extension (Σ.(universes) ⊂_cs Σ'.(universes))
      (extends_decls_part Σ Σ')
      (Retroknowledge.extends Σ.(retroknowledge) Σ'.(retroknowledge)).

  Definition extends_decls (Σ Σ' : global_env) :=
    environment_extension (Σ.(universes) = Σ'.(universes))
      (extends_decls_part Σ Σ')
      (Σ.(retroknowledge) = Σ'.(retroknowledge)).

  Definition extends_strictly_on_decls (Σ Σ' : global_env) :=
    environment_extension (Σ.(universes) ⊂_cs Σ'.(universes))
      (strictly_extends_decls_part Σ Σ')
      (Retroknowledge.extends Σ.(retroknowledge) Σ'.(retroknowledge)).

  Definition strictly_extends_decls (Σ Σ' : global_env) :=
    environment_extension (Σ.(universes) = Σ'.(universes))
      (strictly_extends_decls_part Σ Σ')
      (Σ.(retroknowledge) = Σ'.(retroknowledge)).

  Existing Class extends.
  Existing Class extends_decls.
  Existing Class extends_strictly_on_decls.
  Existing Class strictly_extends_decls.

  Lemma lookup_global_None Σ kn : ~In kn (List.map fst Σ) <-> lookup_global Σ kn = None.
  Proof.
    move: Σ; elim => //=; try tauto.
    move => ??; case: eqb_spec; intuition congruence.
  Qed.

  Lemma hd_error_lookup_globals Σ kn : hd_error (lookup_globals Σ kn) = lookup_global Σ kn.
  Proof.
    move: Σ; elim => //= ?? <-.
    case: eqb_spec => //=.
  Qed.

  Lemma lookup_globals_nil Σ kn : ~In kn (List.map fst Σ) <-> lookup_globals Σ kn = nil.
  Proof.
    rw lookup_global_None-hd_error_lookup_globals.
    case: lookup_globals => //.
  Qed.

  Lemma NoDup_length_lookup_globals Σ
    : NoDup (List.map fst Σ)
      -> forall kn, List.length (lookup_globals Σ kn) = match lookup_global Σ kn with
                                                        | Some _ => 1
                                                        | None => 0
                                                        end.
  Proof.
    move => H kn.
    move: Σ H; elim => //=; try lia.
    move => ?? H. inversion 1; subst.
    move: (H ltac:(assumption)).
    case: eqb_spec => //= ->.
    rw (proj1 (@lookup_global_None _ _)) => //= -> //=.
  Qed.

  Lemma NoDup_lookup_globals_eq Σ
    : NoDup (List.map fst Σ)
      -> forall kn, lookup_globals Σ kn = match lookup_global Σ kn with
                                          | Some v => [v]
                                          | None => []
                                          end.
  Proof.
    move => H kn.
    move: (NoDup_length_lookup_globals Σ H kn) (hd_error_lookup_globals Σ kn).
    repeat destruct ?; subst.
    all: case: lookup_globals; cbn; try congruence.
    move => ? [|]; cbn; congruence.
  Qed.

  Lemma lookup_globals_In Σ kn decl
    : In (kn, decl) Σ <-> In decl (lookup_globals Σ kn).
  Proof.
    move: Σ; elim => //=; try tauto.
    move => [??]?; case: eqb_spec => ? //=; subst => <-; cbn in *; firstorder (subst; auto).
    all: (idtac + constructor); congruence.
  Qed.

  Lemma lookup_global_Some_if_In Σ kn decl
  : lookup_global Σ kn = Some decl -> In (kn, decl) Σ.
  Proof.
    move: Σ; elim => //=; try tauto.
    move => [??]?; case: eqb_spec => ? IH; inversion 1; subst; try rewrite <- IH by assumption.
    all: intuition try congruence; subst.
  Qed.

  Lemma lookup_global_Some_iff_In_NoDup Σ kn decl (H : NoDup (List.map fst Σ))
    : In (kn, decl) Σ <-> lookup_global Σ kn = Some decl.
  Proof.
    rw -hd_error_lookup_globals lookup_globals_In.
    apply NoDup_length_lookup_globals with (kn:=kn) in H; move: H.
    case: lookup_global; case: lookup_globals => [|?[]]; cbn.
    all: try lia.
    all: intuition congruence.
  Qed.

  Lemma lookup_global_extends_NoDup Σ Σ' k d :
    NoDup (List.map fst Σ') ->
    lookup_global Σ k = Some d ->
    extends_decls_part_globals Σ Σ' -> lookup_global Σ' k = Some d.
  Proof.
    rw /= -!hd_error_lookup_globals => Hnd.
    move: (@NoDup_length_lookup_globals _ Hnd k); clear Hnd.
    rw -hd_error_lookup_globals.
    move=> H Hd eq.
    move: (eq k); clear eq.
    case => ls eq.
    move: eq Hd H => ->.
    case: ls => //= ?.
    case => //=.
    case: lookup_globals => //=.
  Qed.

  Lemma lookup_env_extends_NoDup Σ Σ' k d :
    NoDup (List.map fst Σ'.(declarations)) ->
    lookup_env Σ k = Some d ->
    extends Σ Σ' -> lookup_env Σ' k = Some d.
  Proof.
    move => Hnd Hd; case => *.
    eapply lookup_global_extends_NoDup; tea.
  Qed.

  Lemma lookup_globals_app Σ Σ' kn :
    lookup_globals (Σ ++ Σ') kn = lookup_globals Σ kn ++ lookup_globals Σ' kn.
  Proof.
    move: Σ.
    elim => //= ??.
    case: eqb_spec => //= -> -> //=.
  Qed.

  Lemma strictly_extends_decls_extends_part_globals Σ Σ'
    : strictly_extends_decls_part_globals Σ Σ' -> extends_decls_part_globals Σ Σ'.
  Proof.
    case => //= ? -> c.
    rw lookup_globals_app.
    eexists; reflexivity.
  Qed.

  Lemma strictly_extends_decls_extends_part Σ Σ'
    : strictly_extends_decls_part Σ Σ' -> extends_decls_part Σ Σ'.
  Proof. apply strictly_extends_decls_extends_part_globals. Qed.

  #[global] Instance strictly_extends_decls_extends_decls Σ Σ' : strictly_extends_decls Σ Σ' -> extends_decls Σ Σ'.
  Proof.
    destruct Σ, Σ'; case => //= -> ? ->.
    rw /extends_decls; split; try reflexivity.
    now apply strictly_extends_decls_extends_part_globals.
  Qed.

  #[global] Instance strictly_extends_decls_extends_strictly_on_decls Σ Σ' : strictly_extends_decls Σ Σ' -> extends_strictly_on_decls Σ Σ'.
  Proof.
    destruct Σ, Σ'; intros []. cbn in *; subst. split => //=.
    split; [lsets|ucsets]. apply Retroknowledge.extends_refl.
  Qed.

  #[global] Instance extends_decls_extends Σ Σ' : extends_decls Σ Σ' -> extends Σ Σ'.
  Proof.
    destruct Σ, Σ'; intros []. cbn in *; subst. split => //=.
    split; [lsets|ucsets]. apply Retroknowledge.extends_refl.
  Qed.

  #[global] Instance extends_strictly_on_decls_extends Σ Σ' : extends_strictly_on_decls Σ Σ' -> extends Σ Σ'.
  Proof.
    destruct Σ, Σ'; case => //= ? ? ?.
    rw /extends; split => //=.
    now apply strictly_extends_decls_extends_part_globals.
  Qed.

  #[global] Instance strictly_extends_decls_extends_decls_subrel : CRelationClasses.subrelation strictly_extends_decls extends_decls := strictly_extends_decls_extends_decls.
  #[global] Instance strictly_extends_decls_extends_strictly_on_decls_subrel : CRelationClasses.subrelation strictly_extends_decls extends_strictly_on_decls := strictly_extends_decls_extends_strictly_on_decls.
  #[global] Instance extends_decls_extends_subrel : CRelationClasses.subrelation extends_decls extends := extends_decls_extends.
  #[global] Instance extends_strictly_on_decls_extends_subrel : CRelationClasses.subrelation extends_strictly_on_decls extends := extends_strictly_on_decls_extends.
  #[global] Instance strictly_extends_decls_extends_subrel : CRelationClasses.subrelation strictly_extends_decls extends := fun _ => _.

  #[global] Instance strictly_extends_decls_refl : CRelationClasses.Reflexive strictly_extends_decls.
  Proof. red. intros x. split => //; try exists [] => //. Qed.

  #[global] Instance extends_decls_refl : CRelationClasses.Reflexive extends_decls.
  Proof. red. intros x. split => //; try exists [] => //. Qed.

  Lemma extends_strictly_on_decls_refl : CRelationClasses.Reflexive extends_strictly_on_decls.
  Proof. red. intros x. split; [apply incl_cs_refl | try exists [] => // | apply Retroknowledge.extends_refl]. Qed.

  Lemma extends_refl : CRelationClasses.Reflexive extends.
  Proof. red. intros x. split; [apply incl_cs_refl | try exists [] => // | apply Retroknowledge.extends_refl]. Qed.

  (* easy prefers this to the local hypotheses, which is annoying
  #[global] Instance extends_refl : CRelationClasses.Reflexive extends.
  Proof. apply extends_refl. Qed.
  *)

  Lemma extends_decls_part_globals_refl Σ : extends_decls_part_globals Σ Σ.
  Proof. now exists [] => //. Qed.

  Lemma extends_decls_part_refl Σ : extends_decls_part Σ Σ.
  Proof. apply extends_decls_part_globals_refl. Qed.

  Lemma strictly_extends_decls_part_globals_refl (Σ : global_declarations)
    : strictly_extends_decls_part_globals Σ Σ.
  Proof. now exists [] => //. Qed.

  Lemma strictly_extends_decls_part_refl Σ : strictly_extends_decls_part Σ Σ.
  Proof. apply strictly_extends_decls_part_globals_refl. Qed.

  Lemma extends_decls_part_globals_trans Σ Σ' Σ''
    : extends_decls_part_globals Σ Σ' -> extends_decls_part_globals Σ' Σ'' -> extends_decls_part_globals Σ Σ''.
  Proof.
    move => H1 H2 c; move: (H1 c) (H2 c) => [? ->] [? ->].
    now eexists; rw app_assoc.
  Qed.

  Lemma extends_decls_part_trans Σ Σ' Σ''
    : extends_decls_part Σ Σ' -> extends_decls_part Σ' Σ'' -> extends_decls_part Σ Σ''.
  Proof. apply extends_decls_part_globals_trans. Qed.

  Lemma strictly_extends_decls_part_globals_trans (Σ Σ' Σ'' : global_declarations)
    : strictly_extends_decls_part_globals Σ Σ' -> strictly_extends_decls_part_globals Σ' Σ'' -> strictly_extends_decls_part_globals Σ Σ''.
  Proof.
    move => [? ->] [? ->].
    now eexists; rw app_assoc.
  Qed.

  Lemma strictly_extends_decls_part_trans Σ Σ' Σ''
    : strictly_extends_decls_part Σ Σ' -> strictly_extends_decls_part Σ' Σ'' -> strictly_extends_decls_part Σ Σ''.
  Proof. apply strictly_extends_decls_part_globals_trans. Qed.

  Local Ltac extends_trans_t :=
    intros [?] [?] [?] [?] [?]; red; cbn in *; split;
    try solve [ etransitivity; eassumption
              | eapply incl_cs_trans; eassumption
              | eapply strictly_extends_decls_part_globals_trans; eassumption
              | eapply extends_decls_part_globals_trans; eassumption ].

  #[global] Instance strictly_extends_decls_trans : CRelationClasses.Transitive strictly_extends_decls.
  Proof. extends_trans_t. Qed.
  #[global] Instance extends_decls_trans : CRelationClasses.Transitive extends_decls.
  Proof. extends_trans_t. Qed.
  #[global] Instance extends_strictly_on_decls_trans : CRelationClasses.Transitive extends_strictly_on_decls.
  Proof. extends_trans_t. Qed.
  #[global] Instance extends_trans : CRelationClasses.Transitive extends.
  Proof. extends_trans_t. Qed.

  (** Merge two lists of global_declarations, assuming that any globals sharing a name are identical *)
  Definition declared_kername_set (Σ : global_declarations) : KernameSet.t
    := List.fold_right KernameSet.add KernameSet.empty (List.map fst Σ).

  Definition merge_globals (Σ Σ' : global_declarations) : global_declarations
    := let known_kns := declared_kername_set Σ in
       List.filter (fun '(kn, _) => negb (KernameSet.mem kn known_kns)) Σ' ++ Σ.

  Definition merge_global_envs (Σ Σ' : global_env) : global_env
    := {| universes := ContextSet.union Σ.(universes) Σ'.(universes)
       ; declarations := merge_globals Σ.(declarations) Σ'.(declarations)
       ; retroknowledge := Retroknowledge.merge Σ.(retroknowledge) Σ'.(retroknowledge) |}.

  Definition compatible_globals (Σ Σ' : global_declarations) : Prop
    := forall c, lookup_globals Σ c <> [] -> lookup_globals Σ' c <> [] -> lookup_globals Σ c = lookup_globals Σ' c.

  Definition compatible (Σ Σ' : global_env)
    := Retroknowledge.compatible Σ.(retroknowledge) Σ'.(retroknowledge)
       /\ compatible_globals Σ.(declarations) Σ'.(declarations).

  Lemma lookup_globals_filter p Σ c
    : lookup_globals (filter (fun '(kn, _) => p kn) Σ) c = if p c then lookup_globals Σ c else [].
  Proof.
    induction Σ as [|?? IH]; cbn; rdest; cbn; try now repeat destruct ?.
    case: eqb_spec => ?; repeat destruct ?; subst => //=.
    all: rw ?eqb_refl.
    all: try case: eqb_spec => ?; subst.
    all: rw IH //=.
    all: try congruence.
  Qed.

  Lemma strictly_extends_decls_l_merge_globals Σ Σ'
    : strictly_extends_decls_part_globals Σ (merge_globals Σ Σ').
  Proof. now eexists. Qed.

  Lemma extends_l_merge_globals Σ Σ'
    : extends_decls_part_globals Σ (merge_globals Σ Σ').
  Proof.
    rw /merge_globals.
    intro c.
    rw lookup_globals_app lookup_globals_filter.
    eexists; reflexivity.
  Qed.

  Lemma extends_strictly_on_decls_l_merge Σ Σ'
    : extends_strictly_on_decls Σ (merge_global_envs Σ Σ').
  Proof.
    rw /extends_strictly_on_decls/merge_global_envs/merge_globals; cbn.
    split;
      try first [ apply ContextSet.union_spec
                | apply Retroknowledge.extends_l_merge
                | apply strictly_extends_decls_l_merge_globals ].
  Qed.
  #[export] Hint Extern 0 (extends_strictly_on_decls _ (merge_global_envs ?Σ ?Σ')) => simple apply (@extends_strictly_on_decls_l_merge Σ Σ') : typeclass_instances.

  Lemma extends_l_merge Σ Σ'
    : extends Σ (merge_global_envs Σ Σ').
  Proof. exact _. Qed.

  Lemma declared_kername_set_spec
    : forall Σ c, KernameSet.In c (declared_kername_set Σ) <-> List.In c (map fst Σ).
  Proof.
    elim => //=; try setoid_rewrite KernameSetFact.empty_iff => //=.
    move => [? ?] ? IH c //=.
    rw KernameSet.add_spec.
    intuition auto with *.
  Qed.

  Lemma declared_kername_set_mem_iff Σ c
    : KernameSet.mem c (declared_kername_set Σ) <-> List.In c (map fst Σ).
  Proof.
    setoid_rewrite <- KernameSetFact.mem_iff.
    apply declared_kername_set_spec.
  Qed.

  Lemma extends_r_merge_globals Σ Σ'
    : compatible_globals Σ Σ' ->
      extends_decls_part_globals Σ' (merge_globals Σ Σ').
  Proof.
    rw /merge_globals.
    intro H2; cbn.
    cbv [compatible_globals] in *.
    intro c.
    specialize (H2 c).
    rw lookup_globals_app lookup_globals_filter.
    destruct (in_dec eq_dec c (map fst Σ')) as [H'|H'];
      [ exists nil | exists (lookup_globals Σ c) ].
    2: apply lookup_globals_nil in H'; rw H'; clear H'.
    2: now destruct ?; cbn; rw app_nil_r.
    pose proof (lookup_globals_nil Σ c) as Hc.
    rewrite <- !lookup_globals_nil in H2.
    rewrite <- (declared_kername_set_mem_iff Σ) in *.
    destruct KernameSet.mem; cbn in *.
    { intuition auto. }
    { destruct Hc as [Hc _].
      rw Hc ?app_nil_r //=. }
  Qed.

  Lemma extends_r_merge Σ Σ'
    : compatible Σ Σ' -> extends Σ' (merge_global_envs Σ Σ').
  Proof.
    rw /extends/compatible/merge_global_envs/lookup_envs.
    intros [H1 H2].
    split;
      try first [ apply ContextSet.union_spec
                | now apply Retroknowledge.extends_r_merge
                | now apply extends_r_merge_globals ].
  Qed.

  Definition primitive_constant (Σ : global_env) (p : prim_tag) : option kername :=
    match p with
    | primInt => Σ.(retroknowledge).(Retroknowledge.retro_int63)
    | primFloat => Σ.(retroknowledge).(Retroknowledge.retro_float64)
    | primString => Σ.(retroknowledge).(Retroknowledge.retro_string)
    | primArray => Σ.(retroknowledge).(Retroknowledge.retro_array)
    end.

  Definition tImpl (sdom scodom : Sort.t) (dom codom : term) : term :=
    tProd {| binder_name := nAnon; binder_relevance := rel_of_Type |}
      sdom scodom dom (lift 1 0 codom).

  Definition array_uctx := ([nAnon], UnivConstraintSet.empty).

  Definition primitive_invariants (p : prim_tag) (cdecl : constant_body) :=
    match p with
    | primInt | primFloat | primString =>
     [/\ cdecl.(cst_type) = tSort Sort.type0, cdecl.(cst_body) = None &
          cdecl.(cst_universes) = Monomorphic_ctx]
    | primArray =>
      let s := sType (Universe.of_level (Level.lvar 0)) in
      [/\ cdecl.(cst_type) = tImpl (Sort.super s) (Sort.super s) (tSort s) (tSort s), cdecl.(cst_body) = None &
        cdecl.(cst_universes) = Polymorphic_ctx array_uctx]
    end.

  (** A context of global declarations + global universe constraints,
      i.e. a global environment *)

  Definition global_env_ext : Type := global_env * universes_decl.

  (** Use a coercion for this common projection of the global context. *)
  Definition fst_ctx : global_env_ext -> global_env := fst.
  Coercion fst_ctx : global_env_ext >-> global_env.

  Definition empty_ext (Σ : global_env) : global_env_ext
    := (Σ, Monomorphic_ctx).

  (** *** Programs

    A set of declarations and a term, as produced by [MetaRocq Quote Recursively]. *)

  Definition program : Type := global_env * term.

  (** Make a lambda/let-in string of abstractions from a context [Γ], ending with term [t]. *)

  (** [mkLambda_or_LetIn d T s t] abstracts [d] over the term [t], whose type
      is [T] and whose type's sort is [s].  An annotated [tLambda] records the
      codomain, so the type has to be threaded along with the term. *)
  Definition mkLambda_or_LetIn (d : context_decl) (T : term) (s : Sort.t) (t : term) : term :=
    match d.(decl_body) with
    | None => tLambda d.(decl_name) d.(decl_sort) s d.(decl_type) T t
    | Some b => tLetIn d.(decl_name) d.(decl_sort) b d.(decl_type) t T
    end.

  (** The type of [mkLambda_or_LetIn d T s t], with its own sort.  A let
      abstraction is typed by its zeta reduct, which is what an annotated
      [tLetIn] records. *)
  Definition type_of_lambda_or_LetIn (d : context_decl) (Ts : term × Sort.t) : term × Sort.t :=
    match d.(decl_body) with
    | None => (tProd d.(decl_name) d.(decl_sort) Ts.2 d.(decl_type) Ts.1,
               Sort.sort_of_product d.(decl_sort) Ts.2)
    | Some b => (subst [b] 0 Ts.1, Ts.2)
    end.

  Definition it_type_of_lambda_or_LetIn (l : context) (Ts : term × Sort.t) : term × Sort.t :=
    List.fold_left (fun acc d => type_of_lambda_or_LetIn d acc) l Ts.

  Definition it_mkLambda_or_LetIn (l : context) (T : term) (s : Sort.t) (t : term) : term :=
    fst (List.fold_left
           (fun acc d => (mkLambda_or_LetIn d (snd acc).1 (snd acc).2 (fst acc),
                          type_of_lambda_or_LetIn d (snd acc)))
           l (t, (T, s))).

  (** Make a prod/let-in string of abstractions from a context [Γ], ending with term [t]. *)

  (** [mkProd_or_LetIn d s t] binds [d] over the TYPE [t], whose sort is [s]. *)
  Definition mkProd_or_LetIn (d : context_decl) (s : Sort.t) (t : term) : term :=
    match d.(decl_body) with
    | None => tProd d.(decl_name) d.(decl_sort) s d.(decl_type) t
    | Some b => tLetIn d.(decl_name) d.(decl_sort) b d.(decl_type) t (tSort s)
    end.

  (** The sort of [mkProd_or_LetIn d s t].  A let binding keeps the sort of its
      body, since the type of [tLetIn ... (tSort s)] is [tSort s]. *)
  Definition sort_of_prod_or_LetIn (d : context_decl) (s : Sort.t) : Sort.t :=
    match d.(decl_body) with
    | None => Sort.sort_of_product d.(decl_sort) s
    | Some _ => s
    end.

  Definition it_sort_of_prod (l : context) (s : Sort.t) : Sort.t :=
    List.fold_left (fun acc d => sort_of_prod_or_LetIn d acc) l s.

  Definition it_mkProd_or_LetIn (l : context) (s : Sort.t) (t : term) : term :=
    fst (List.fold_left
           (fun acc d => (mkProd_or_LetIn d (snd acc) (fst acc),
                          sort_of_prod_or_LetIn d (snd acc)))
           l (t, s)).

  Lemma it_sort_of_prod_app l l' s :
    it_sort_of_prod (l ++ l') s = it_sort_of_prod l' (it_sort_of_prod l s).
  Proof. induction l in l', s |- *; simpl; auto. Qed.

  Lemma it_mkProd_or_LetIn_fold l s t :
    List.fold_left
      (fun acc d => (mkProd_or_LetIn d (snd acc) (fst acc),
                     sort_of_prod_or_LetIn d (snd acc))) l (t, s)
    = (it_mkProd_or_LetIn l s t, it_sort_of_prod l s).
  Proof.
    induction l in s, t |- *; simpl; auto.
  Qed.

  Lemma it_mkProd_or_LetIn_app l l' s t :
    it_mkProd_or_LetIn (l ++ l') s t
    = it_mkProd_or_LetIn l' (it_sort_of_prod l s) (it_mkProd_or_LetIn l s t).
  Proof.
    rw /it_mkProd_or_LetIn fold_left_app it_mkProd_or_LetIn_fold //.
  Qed.

  (** ** Application spines

    Applying a head whose type is [it_mkProd_or_LetIn Δ s T] to [args]
    produces one annotated node per argument, and each annotation is the
    product the head's type presents at that step.  [app_spine_tel] walks the
    TELESCOPE [Δt], outermost declaration first, carrying [σ], the arguments
    taken so far, most recent first.

    A let declaration consumes no argument: the residual type is a [tLetIn],
    and the node that follows needs its zeta reduct, which is what putting the
    let's body into [σ] computes.  The recursion is structural in the
    telescope, so no fuel and no well-founded measure are needed.  That is the
    difference between walking a CONTEXT, which is given, and walking a TYPE,
    where the same zeta steps would break the recursion. *)
  Fixpoint app_spine_tel (Δt : list context_decl) (s : Sort.t) (T : term)
      (σ : list term) (args : list term) {struct Δt} : list app_annot :=
    match Δt with
    | [] => []
    | d :: Δt' =>
      match d.(decl_body) with
      | Some b => app_spine_tel Δt' s T (subst σ 0 b :: σ) args
      | None =>
        match args with
        | [] => []
        | a :: args' =>
          mk_app_annot d.(decl_name) d.(decl_sort)
            (it_sort_of_prod (List.rev Δt') s)
            (subst σ 0 d.(decl_type))
            (* The codomain lives under this node's binder, so the arguments
               taken so far are substituted one level in. *)
            (subst σ 1 (it_mkProd_or_LetIn (List.rev Δt') s T))
            a
          :: app_spine_tel Δt' s T (a :: σ) args'
        end
      end
    end.

  (** [app_spine Δ s T args] annotates the application of a head of type
      [it_mkProd_or_LetIn Δ s T] to [args]. *)
  Definition app_spine (Δ : context) (s : Sort.t) (T : term) (args : list term) :=
    app_spine_tel (List.rev Δ) s T [] args.

  Fixpoint reln (l : list term) (p : nat) (Γ0 : list context_decl) {struct Γ0} : list term :=
    match Γ0 with
    | [] => l
    | {| decl_body := Some _ |} :: hyps => reln l (p + 1) hyps
    | {| decl_body := None |} :: hyps => reln (tRel p :: l) (p + 1) hyps
    end.

  Definition to_extended_list_k Γ k := reln [] k Γ.
  Definition to_extended_list Γ := to_extended_list_k Γ 0.

  Lemma reln_fold f ctx n acc :
    reln acc n (fold_context_k f ctx) =
    reln acc n ctx.
  Proof.
    induction ctx as [|[na [b|] ty] ctx] in n, acc |- *; simpl; auto;
      rw fold_context_k_snoc0 /=; apply IHctx.
  Qed.

  Lemma reln_list_lift_above l p Γ :
    Forall (fun x => exists n, x = tRel n /\ p <= n /\ n < p + length Γ) l ->
    Forall (fun x => exists n, x = tRel n /\ p <= n /\ n < p + length Γ) (reln l p Γ).
  Proof.
    generalize (Nat.le_refl p).
    generalize p at 1 3 5.
    induction Γ in p, l |- *. simpl. auto.
    intros. destruct a. destruct decl_body. simpl.
    assert(p0 <= S p) by lia.
    specialize (IHΓ l (S p) p0 H1). rewrite <- Nat.add_succ_comm, Nat.add_1_r.
    simpl in *. rewrite <- Nat.add_succ_comm in H0. eauto.
    simpl in *.
    specialize (IHΓ (tRel p :: l) (S p) p0 ltac:(lia)).
    rewrite <- Nat.add_succ_comm, Nat.add_1_r.
    eapply IHΓ. simpl in *. rewrite <- Nat.add_succ_comm in H0. auto.
    simpl in *.
    constructor. exists p. intuition lia. auto.
  Qed.

  Lemma to_extended_list_k_spec Γ k :
    Forall (fun x => exists n, x = tRel n /\ k <= n /\ n < k + length Γ)
           (to_extended_list_k Γ k).
  Proof.
    pose (reln_list_lift_above [] k Γ).
    unfold to_extended_list_k.
    forward f. constructor. apply f.
  Qed.

  Lemma to_extended_list_lift_above Γ :
    Forall (fun x => exists n, x = tRel n /\ n < length Γ) (to_extended_list Γ).
  Proof.
    pose (reln_list_lift_above [] 0 Γ).
    unfold to_extended_list.
    forward f. constructor. eapply Forall_impl; eauto. intros.
    destruct H; eexists; intuition eauto.
  Qed.

  Fixpoint reln_alt p (Γ : context) :=
    match Γ with
    | [] => []
    | {| decl_body := Some _ |} :: Γ => reln_alt (p + 1) Γ
    | {| decl_body := None |} :: Γ => tRel p :: reln_alt (p + 1) Γ
    end.

  Lemma reln_alt_eq l Γ k : reln l k Γ = List.rev (reln_alt k Γ) ++ l.
  Proof.
    induction Γ in l, k |- *; simpl; auto.
    destruct a as [na [body|] ty]; simpl.
    now rw IHΓ.
    now rw IHΓ -app_assoc.
  Qed.

  Lemma to_extended_list_k_cons d Γ k :
    to_extended_list_k (d :: Γ) k =
    match d.(decl_body) with
    | None => to_extended_list_k Γ (S k) ++ [tRel k]
    | Some b => to_extended_list_k Γ (S k)
    end.
  Proof.
    unfold to_extended_list_k.
    rw reln_alt_eq. simpl.
    destruct d as [na [body|] ty]. simpl.
    now rw reln_alt_eq Nat.add_1_r.
    simpl. rw reln_alt_eq.
    now rewrite <- app_assoc, !app_nil_r, Nat.add_1_r.
  Qed.


  (** The block's inductive TYPES on their own: the same declaration with every
      constructor and every projection removed.

      A constructor's type names the inductives of its own block, since a fully
      applied [tInd] carries its arguments and so cannot be obtained by
      substituting a head into an application spine.  There is therefore no
      context of arities to type a constructor type in, and no substitution of
      the block's inductives for its variables: a constructor is typed in the
      environment extended with this declaration, which is what Lean's kernel
      does when it adds the inductive types before checking the constructors.
      Dropping the constructors and projections prevents their use before they
      are checked. Absent elimination metadata also forbids case analysis:
      an unfinished block must not be mistaken for a genuinely empty inductive. *)
  Definition arities_body (idecl : one_inductive_body) :=
    {| ind_name := idecl.(ind_name);
       ind_indices := idecl.(ind_indices);
       ind_sort := idecl.(ind_sort);
       ind_type := idecl.(ind_type);
       ind_type_sort := idecl.(ind_type_sort);
       ind_kelim := None;
       ind_ctors := [];
       ind_projs := [];
       ind_relevance := idecl.(ind_relevance) |}.

  Definition arities_decl (mdecl : mutual_inductive_body) :=
    {| ind_finite := mdecl.(ind_finite);
       ind_npars := mdecl.(ind_npars); ind_npars_rec := mdecl.(ind_npars_rec);
       ind_params := mdecl.(ind_params);
       ind_bodies := map arities_body mdecl.(ind_bodies);
       ind_universes := mdecl.(ind_universes);
       (* A block is not cumulative inside its own declaration: its
          constructors are typed before its variance is established. *)
       ind_variance := None |}.

  Lemma arities_decl_idempotent mdecl :
    arities_decl (arities_decl mdecl) = arities_decl mdecl.
  Proof.
    destruct mdecl as [finite npars nrec params bodies univs variance].
    unfold arities_decl; cbn. f_equal.
    induction bodies as [|body bodies ih]; cbn; [reflexivity|].
    now rewrite ih.
  Qed.

  Lemma arities_decl_bodies_length mdecl :
    #|(arities_decl mdecl).(ind_bodies)| = #|mdecl.(ind_bodies)|.
  Proof. rw /arities_decl /=. now len. Qed.
  #[global] Hint Rewrite arities_decl_bodies_length : len.

  (** The environment a constructor of the block [kn] is typed in: [Σ] with the
      block's arities declared under that name, and the same universe
      declaration, since the constructor's type is stored at the block's
      abstract instance. *)
  Definition arities_env (Σ : global_env_ext) (kn : kername)
      (mdecl : mutual_inductive_body) : global_env_ext :=
    (add_global_decl Σ.1 (kn, InductiveDecl (arities_decl mdecl)), Σ.2).

  Definition map_mutual_inductive_body f m :=
    match m with
    | Build_mutual_inductive_body finite ind_npars ind_npars_rec ind_pars ind_bodies ind_universes ind_variance =>
      let pars := fold_context_k f ind_pars in
      Build_mutual_inductive_body finite ind_npars ind_npars_rec pars
                                  (map (map_one_inductive_body (context_assumptions pars) f) ind_bodies)
                                  ind_universes ind_variance
    end.

  Lemma ind_type_map f npars_ass oib :
    ind_type (map_one_inductive_body npars_ass f oib) = f 0 (ind_type oib).
  Proof. destruct oib. reflexivity. Qed.

  Lemma ind_ctors_map f npars_ass oib :
    ind_ctors (map_one_inductive_body npars_ass f oib) =
    map (map_constructor_body npars_ass f) (ind_ctors oib).
  Proof. destruct oib; simpl; reflexivity. Qed.

  Lemma ind_pars_map f m :
    ind_params (map_mutual_inductive_body f m) =
    fold_context_k f (ind_params m).
  Proof. destruct m; simpl; reflexivity. Qed.

  Lemma ind_projs_map f npars_ass oib :
    ind_projs (map_one_inductive_body npars_ass f oib) =
    map (map_projection_body npars_ass f) (ind_projs oib).
  Proof. destruct oib; simpl. reflexivity. Qed.

  (** The projections of a record, applied to [tRel 0].  An annotated [tProj]
      records the instance and the parameters of the scrutinee's type, so they
      are arguments here.  They are plain terms: the scrutinee's type is the
      fully applied [tInd] node they are the arguments of. *)
  (** [sorts] gives the sort of each projection's instantiated type, in the
      order of [ind_projs]; an annotated [tProj] records it.  The default is
      unreachable for a well-formed record, where [on_projs_all] makes the
      list long enough. *)
  Fixpoint projs ind npars u (params : list term) (sorts : list Sort.t) k :=
    match k with
    | 0 => []
    | S k' =>
      let s := match nth_error sorts k' with Some s => s | None => Sort.type0 end in
      (tProj (mkProjection ind npars k') u params s (tRel 0))
        :: projs ind npars u params sorts k'
    end.

  Lemma projs_length ind npars u params sorts k : #|projs ind npars u params sorts k| = k.
  Proof. induction k; simpl; auto. Qed.

  Lemma context_assumptions_fold Γ f : context_assumptions (fold_context_k f Γ) = context_assumptions Γ.
  Proof.
    rw fold_context_k_alt.
    unfold mapi. generalize 0 (Nat.pred #|Γ|).
    induction Γ as [|[na [body|] ty ?] tl]; cbn; intros; eauto.
  Qed.
  #[global] Hint Rewrite context_assumptions_fold : len.

  Lemma nth_error_fold_context_k (f : nat -> term -> term):
    forall (Γ' Γ'' : context) (v : nat),
      v < length Γ' -> forall nth,
        nth_error Γ' v = Some nth ->
        nth_error (fold_context_k f Γ') v = Some (map_decl (f (length Γ' - S v)) nth).
  Proof.
    induction Γ'; intros.
    - easy.
    - simpl. destruct v; rw fold_context_k_snoc0.
      + simpl. repeat f_equal; try lia. simpl in *. congruence.
      + simpl. apply IHΓ'; simpl in *; (lia || congruence).
  Qed.

  Lemma nth_error_fold_context_k_eq:
    forall (Γ' : context) (v : nat) (f : nat -> term -> term),
      nth_error (fold_context_k f Γ') v =
      option_map (map_decl (f (length Γ' - S v))) (nth_error Γ' v).
  Proof.
    induction Γ'; intros.
    - simpl. unfold fold_context_k; simpl. now rw nth_error_nil.
    - simpl. destruct v; rw fold_context_k_snoc0.
      + simpl. repeat f_equal; try lia.
      + simpl. apply IHΓ'; simpl in *; (lia || congruence).
  Qed.

  Lemma nth_error_ge {Γ Γ' Γ'' : context} {v} (f : nat -> term -> term) :
    length Γ' <= v ->
    nth_error (Γ' ++ Γ) v =
    nth_error (fold_context_k f Γ' ++ Γ'' ++ Γ) (length Γ'' + v).
  Proof.
    intros Hv.
    rewrite -> !nth_error_app_ge, ?fold_context_k_length. f_equal. lia.
    rw fold_context_k_length. lia.
    rw fold_context_k_length. lia. auto.
  Qed.

  Lemma nth_error_lt {Γ Γ' Γ'' : context} {v} (f : nat -> term -> term) :
    v < length Γ' ->
    nth_error (fold_context_k f Γ' ++ Γ'' ++ Γ) v =
    option_map (map_decl (f (length Γ' - S v))) (nth_error (Γ' ++ Γ) v).
  Proof.
    simpl. intros Hv.
    rewrite -> !nth_error_app_lt.
    rw nth_error_fold_context_k_eq.
    do 2 f_equal. lia. now rw fold_context_k_length.
  Qed.

  Lemma context_assumptions_length_bound Γ : context_assumptions Γ <= #|Γ|.
  Proof.
    induction Γ; simpl; auto. destruct a as [? [?|] ?]; simpl; auto.
    lia.
  Qed.

  Lemma context_assumptions_map f Γ : context_assumptions (map_context f Γ) = context_assumptions Γ.
  Proof.
    induction Γ as [|[? [?|] ?] ?]; simpl; auto.
  Qed.

  Lemma context_assumptions_app Γ Δ : context_assumptions (Γ ++ Δ) =
    context_assumptions Γ + context_assumptions Δ.
  Proof.
    induction Γ as [|[? [] ?] ?]; simpl; auto.
  Qed.

  Lemma context_assumptions_rev Γ : context_assumptions (List.rev Γ) = context_assumptions Γ.
  Proof using Type.
    induction Γ; simpl; auto. rw context_assumptions_app IHΓ /=.
    destruct (decl_body a); simpl; lia.
  Qed.


  Lemma context_assumptions_mapi f Γ : context_assumptions (mapi (fun i => map_decl (f i)) Γ) =
    context_assumptions Γ.
  Proof.
    rw /mapi; generalize 0.
    induction Γ; simpl; intros; eauto.
    destruct a as [? [b|] ?]; simpl; auto.
  Qed.

  #[global] Hint Rewrite context_assumptions_map context_assumptions_mapi context_assumptions_app : len.

  Lemma context_assumptions_map_su fs f Γ :
    context_assumptions (map_context_su fs f Γ) = context_assumptions Γ.
  Proof. induction Γ as [|[? [] ? ?] ?]; simpl; auto. Qed.

  Lemma context_assumptions_subst_instance u Γ :
    context_assumptions (subst_instance u Γ) =
    context_assumptions Γ.
  Proof. apply context_assumptions_map_su. Qed.

  Lemma context_assumptions_subst_context s k Γ :
    context_assumptions (subst_context s k Γ) =
    context_assumptions Γ.
  Proof. apply context_assumptions_fold. Qed.

  Lemma context_assumptions_lift_context n k Γ :
    context_assumptions (lift_context n k Γ) =
    context_assumptions Γ.
  Proof. apply context_assumptions_fold. Qed.

  #[global] Hint Rewrite context_assumptions_subst_instance
     context_assumptions_subst_context context_assumptions_lift_context : len.

  (** Lifting a relation to declarations, without alpha renaming. *)
  (** [Ps] relates the declarations' sorts.  Annotated binder nodes carry the
      sort of the type they bind, so a relation on declarations that only
      related their types would not lift to the terms built from them. *)
  Inductive All_decls (P : term -> term -> Type) (Ps : Sort.t -> Sort.t -> Type)
    : context_decl -> context_decl -> Type :=
  | on_vass na s s' t t' :
    Ps s s' ->
    P t t' ->
    All_decls P Ps (vass na s t) (vass na s' t')

  | on_vdef na s s' b t b' t' :
    Ps s s' ->
    P b b' ->
    P t t' ->
    All_decls P Ps (vdef na s b t) (vdef na s' b' t').
  (* Scheme All for All_decls. *)
  Derive Signature NoConfusion for All_decls.

  (** Allow alpha-renaming of binders *)
  Inductive All_decls_alpha (P : term -> term -> Type) (Ps : Sort.t -> Sort.t -> Type)
    : context_decl -> context_decl -> Type :=
  | on_vass_alpha na na' s s' t t' :
    eq_binder_annot na na' ->
    Ps s s' ->
    P t t' ->
    All_decls_alpha P Ps (vass na s t) (vass na' s' t')

  | on_vdef_alpha na na' s s' b t b' t' :
    eq_binder_annot na na' ->
    Ps s s' ->
    P b b' ->
    P t t' ->
    All_decls_alpha P Ps (vdef na s b t) (vdef na' s' b' t').
  (* Scheme All for All_decls_alpha. *)
  Derive Signature NoConfusion for All_decls_alpha.

  Lemma All_decls_impl (P Q : term -> term -> Type) (Ps Qs : Sort.t -> Sort.t -> Type) d d' :
    All_decls P Ps d d' ->
    (forall t t', P t t' -> Q t t') ->
    (forall s s', Ps s s' -> Qs s s') ->
    All_decls Q Qs d d'.
  Proof.
    intros ond H Hs; destruct ond; constructor; auto.
  Qed.

  Lemma All_decls_alpha_impl (P Q : term -> term -> Type) (Ps Qs : Sort.t -> Sort.t -> Type) d d' :
    All_decls_alpha P Ps d d' ->
    (forall t t', P t t' -> Q t t') ->
    (forall s s', Ps s s' -> Qs s s') ->
    All_decls_alpha Q Qs d d'.
  Proof.
    intros ond H Hs; destruct ond; constructor; auto.
  Qed.

  Lemma All_decls_to_alpha (P : term -> term -> Type) (Ps : Sort.t -> Sort.t -> Type) d d' :
    All_decls P Ps d d' ->
    All_decls_alpha P Ps d d'.
  Proof.
    intros []; constructor; auto; reflexivity.
  Qed.

  Definition All2_fold_over (P : context -> context -> context_decl -> context_decl -> Type) Γ Γ' :=
    All2_fold (All_over P Γ Γ').

  Abbreviation on_decls P Ps := (fun Γ Γ' => All_decls (P Γ Γ') Ps).
  Abbreviation on_contexts P Ps := (All2_fold (on_decls P Ps)).
  Abbreviation on_contexts_over P Ps Γ Γ' := (All2_fold (All_over (on_decls P Ps) Γ Γ')).

End Environment.

Module Type EnvironmentSig (T : Term).
 Include Environment T.
End EnvironmentSig.

Module Type EnvironmentDecide (T : Term) (Import E : EnvironmentSig T).
  #[export] Declare Instance context_eq_dec : EqDec context.
  #[export] Declare Instance constructor_body_eq_dec : EqDec constructor_body.
  #[export] Declare Instance projection_body_eq_dec : EqDec projection_body.
  #[export] Declare Instance one_inductive_body_eq_dec : EqDec one_inductive_body.
  #[export] Declare Instance mutual_inductive_body_eq_dec : EqDec mutual_inductive_body.
  #[export] Declare Instance constant_body_eq_dec : EqDec constant_body.
  #[export] Declare Instance global_decl_eq_dec : EqDec global_decl.
  #[export] Hint Extern 0 (ReflectEq context) => exact (@EqDec_ReflectEq context context_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq constructor_body) => exact (@EqDec_ReflectEq constructor_body constructor_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq projection_body) => exact (@EqDec_ReflectEq projection_body projection_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq one_inductive_body) => exact (@EqDec_ReflectEq one_inductive_body one_inductive_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq mutual_inductive_body) => exact (@EqDec_ReflectEq mutual_inductive_body mutual_inductive_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq constant_body) => exact (@EqDec_ReflectEq constant_body constant_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq global_decl) => exact (@EqDec_ReflectEq global_decl global_decl_eq_dec) : typeclass_instances.
End EnvironmentDecide.

Module EnvironmentDecideReflectInstances (T : Term) (Import E : EnvironmentSig T) (Import EDec : EnvironmentDecide T E).
  #[export] Hint Extern 0 (ReflectEq context) => exact (@EqDec_ReflectEq context context_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq constructor_body) => exact (@EqDec_ReflectEq constructor_body constructor_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq projection_body) => exact (@EqDec_ReflectEq projection_body projection_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq one_inductive_body) => exact (@EqDec_ReflectEq one_inductive_body one_inductive_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq mutual_inductive_body) => exact (@EqDec_ReflectEq mutual_inductive_body mutual_inductive_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq constant_body) => exact (@EqDec_ReflectEq constant_body constant_body_eq_dec) : typeclass_instances.
  #[export] Hint Extern 0 (ReflectEq global_decl) => exact (@EqDec_ReflectEq global_decl global_decl_eq_dec) : typeclass_instances.
End EnvironmentDecideReflectInstances.

Module Type TermUtils (T: Term) (E: EnvironmentSig T).
  Import T E.

  (** There is no [inds] any more: it built the substitution that replaced a
      block's inductives, seen as variables of a context of arities, by [tInd]
      nodes.  A fully applied [tInd] carries its arguments, so such a
      substitution cannot produce one, and a constructor type names its block
      instead of abstracting over it. *)
  Parameter Inline destArity : context -> term -> option (context × Sort.t).

  (** The syntax-specific well-formedness of a block's variance declaration
      ([ind_variance]), asked for by [on_inductive]. *)
  Parameter Inline inductive_variance_ok : kername -> mutual_inductive_body -> bool.

  (** The arities-only copy of a block, in which its constructors are typed,
      declares no variance, and that is well formed. *)
  Parameter inductive_variance_ok_arities_decl : forall kn mdecl,
    inductive_variance_ok kn mdecl = true -> inductive_variance_ok kn (arities_decl mdecl) = true.

End TermUtils.
