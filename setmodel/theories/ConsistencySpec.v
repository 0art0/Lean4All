(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect PCUICCumulativitySpec.
From MetaRocq.SafeChecker.guard Require Import PCUICStructuralGuard.

(** * Consistency

    REVIEW SURFACE.  The statement proved, in [Consistency.v], for every model
    of the set theory [SetTheory.IZFU]: in a well-formed environment, there is
    no closed proof of [forall P : SProp, P] (resp. [forall P : Prop, P] when
    the propositional sort is [Prop]).

    The environment may declare inductive types that are variants,
    recursive inductive types that are propositions, and recursive inductive
    types in [Type] whose recursive arguments are functions into the block
    (see [only_supported]; the types of a block in [Type] may be in
    different universes and its recursive arguments may instantiate the
    parameters non-uniformly), and axioms (constants without a body) whose
    types are among the propositions of [safe_axiom_type] (see
    [safe_axioms]): proof irrelevance, uniqueness of identity proofs,
    propositional and functional extensionality.  Other axioms are not
    covered, in particular not Lean's [Quot.sound] nor Rocq's [eq_rect_eq]
    and [JMeq_eq].  Two features of the kernel are
    excluded ([plain_decl]): positivity that needs reducing a constructor
    argument's type, and large elimination of a strict proposition with
    data fields determined by its indices.  The inductive types may be
    [Finite], so fixpoints over them are allowed, including fixpoints into
    [Type] over a recursive proposition with singleton elimination (the
    recursion of [Acc_rect]).  As a corollary, no closed term inhabits a
    declared inductive type without constructors, in any sort.  For every
    model of [SetTheory.IZFU_EM], IZFU with excluded middle on membership,
    the same holds with excluded middle among the axioms
    ([ConsistencyEMSig]), and for every model of [SetTheory.IZFU_AC],
    IZFU_EM with a global choice operator, with excluded middle and the
    axiom of choice ([choice_axiom_type]: Lean's [Classical.choice], Rocq's
    [constructive_indefinite_description] and [epsilon_statement]) among
    the axioms ([ConsistencyACSig]).

    The statement depends on the guard condition of fixpoints.  Typing is
    taken with the recursor-shaped guard [structural_guard_checker]
    ([PCUICStructuralGuard]), whose obligations [guard_obligations] that
    [type_Fix] asks of a block of fixpoints are those of [PCUICFixShape]
    ([structural_obligations_spec]), where the body of every definition is
    a minor premise of the recursor of the inductive type it recurses on.
    Without a guard ([accept_all_guard]) the kernel accepts
    [(fix f (n : nat) : False := f n) 0].

    Excluded, besides the axioms and kernel features above: recursive
    mutual blocks mixing propositions and types in [Type] (a recursive block
    is a [prop_block] or a [rel_block]; a [variant_decl] may mix sorts, but
    none of its types mentions the block, see [supported_decl]); cofixpoints (the
    structural guard rejects every block of cofixpoints); primitive values
    (the kernel has no typing rule for them, and a primitive type, a
    constant without a body whose type is a sort, is not a safe axiom).

    The product annotations in the statements below are the sorts of the
    domain and codomain of [forall P : SProp, P] (resp. [Prop]); the kernel
    has no cumulativity, so every typing of that product assigns these
    sorts and fixing them loses no generality.

    [only_supported] and [safe_axioms] are decidable: [SupportedDec.v]
    gives [only_supportedb], [safe_axiomsb], [classical_safe_axiomsb] and
    [choice_safe_axiomsb] with their reflection lemmas. *)

(** ** Safe axioms

    An axiom, a constant without a body, is admitted when its type is one of
    the propositions of [safe_axiom_type], all true in the set model: proof
    irrelevance, uniqueness of identity proofs (as [UIP], [UIP_refl] and
    Streicher's [K]), propositional extensionality, functional
    extensionality, for [classical_safe_axioms] and [choice_safe_axioms]
    excluded middle, and for [choice_safe_axioms] only the forms of the
    axiom of choice of [choice_axiom_type], which are not propositions: they
    denote an element of their type chosen in the model.  The type is matched against the declarations BEFORE the axiom,
    and the inductive types and constants it mentions ([eq], [and], [iff],
    Lean's [Iff], [or], [False], [not], Lean's [Nonempty], Rocq's
    [inhabited], [ex], [sig]) are recognised by the shape of their
    declarations, never by name.  Binder names and universe levels and
    instances are not matched.  The sorts that decide whether a product, an
    application or a function is a proposition or a proof are matched; the
    other annotations, which the interpretation does not read, are not,
    with two exceptions: the sort [sh] of the premise of
    [streicher_k_type] must be propositional, and the types of [f] and [g]
    in [funext_type] must carry equal annotations.  De Bruijn indices count
    from the innermost binder: in [forall (P : Prop) (p q : P), p = q],
    [P], [p] and [q] are [tRel 2], [tRel 1] and [tRel 0] in the conclusion.
    Contexts, as [ind_params] and [cstr_args], are listed innermost first;
    the comment of each shape gives the context of its subterms, innermost
    first. *)

Definition prop_sort (s : sort) : bool := Sort.is_propositional s.
Definition type_sort (s : sort) : bool := negb (Sort.is_propositional s).

(** An inductive type, the only type of its block, whose declaration in
    [decls] has the shape [shape]. *)
Definition ind_shaped (shape : mutual_inductive_body -> bool) (decls : global_declarations)
    (ind : inductive) : bool :=
  match lookup_global decls ind.(inductive_mind), ind.(inductive_ind) with
  | Some (InductiveDecl mdecl), 0 => shape mdecl
  | _, _ => false
  end.

(** A constant whose declaration in [decls] has the shape [shape]. *)
Definition const_shaped (shape : constant_body -> bool) (decls : global_declarations) (c : kername) : bool :=
  match lookup_global decls c with
  | Some (ConstantDecl cb) => shape cb
  | _ => false
  end.

(** [Inductive eq (A : Type) (x : A) : A -> Prop := eq_refl : eq A x x], [A]
    in any sort.  Parameters [x; A]; the index and the constructor's
    index under [x; A]. *)
Definition eq_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tRel 0 |};
                      {| decl_body := None; decl_type := tSort _ |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [{| decl_body := None; decl_type := tRel 1 |}];
                        ind_ctors := [{| cstr_args := []; cstr_indices := [tRel 0] |}] |}] |} =>
    prop_sort s
  | _ => false
  end.

(** [Inductive Nonempty (A : Sort u) : Prop := intro : A -> Nonempty A]
    (Lean) or [Inductive inhabited (A : Type) : Prop := inhabits : A ->
    inhabited A] (Rocq), [A] in any sort.  Parameter [A]; the field under
    [A]. *)
Definition nonempty_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 1;
       ind_params := [{| decl_body := None; decl_type := tSort _ |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None; decl_type := tRel 0 |}];
                                         cstr_indices := [] |}] |}] |} =>
    prop_sort s
  | _ => false
  end.

(** A proposition [I (A B : Prop)] with one constructor of two arguments,
    whose types satisfy [ta] and [tb]: parameters [B; A], [a] under
    [B; A], [b] under [a; B; A]. *)
Definition two_field_shape (ta tb : term -> bool) (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tSort sB |};
                      {| decl_body := None; decl_type := tSort sA |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None; decl_type := b |};
                                                       {| decl_body := None; decl_type := a |}];
                                         cstr_indices := [] |}] |}] |} =>
    forallb prop_sort [sA; sB; s] && ta a && tb b
  | _ => false
  end.

(** [Inductive and (A B : Prop) : Prop := conj : A -> B -> and A B]. *)
Definition and_shape : mutual_inductive_body -> bool :=
  two_field_shape (fun a => match a with tRel 1 => true | _ => false end)
                  (fun b => match b with tRel 1 => true | _ => false end).

(** Lean's [structure Iff (a b : Prop) : Prop where intro :: mp : a -> b
    mpr : b -> a].  [Iff] may be a record with primitive projections: the
    shape does not look at [ind_projs], [ind_kelim] or [ind_finite]. *)
Definition Iff_shape : mutual_inductive_body -> bool :=
  two_field_shape (fun a => match a with tProd _ _ s (tRel 1) (tRel 1) => prop_sort s | _ => false end)
                  (fun b => match b with tProd _ _ s (tRel 1) (tRel 3) => prop_sort s | _ => false end).

(** [Definition iff (A B : Prop) : Prop := and (A -> B) (B -> A)].  The
    body of the inner abstraction under [B; A]. *)
Definition iff_shape (decls : global_declarations) (cb : constant_body) : bool :=
  match cb.(cst_body) with
  | Some (tLambda _ _ l1 (tSort sA) _ (tLambda _ _ l2 (tSort sB) _
      (tInd a _ [tProd _ _ s1 (tRel 1) (tRel 1); tProd _ _ s2 (tRel 0) (tRel 2)]))) =>
    forallb prop_sort [sA; sB; s1; s2] && type_sort l1 && type_sort l2 && ind_shaped and_shape decls a
  | _ => false
  end.

(** [P <-> Q], where [P] and [Q] are [tRel 1] and [tRel 0]: Rocq's [iff P Q]
    or Lean's [Iff P Q]. *)
Definition is_iff (decls : global_declarations) (t : term) : bool :=
  match t with
  | tApp _ _ a1 _ _ (tApp _ _ a2 _ _ (tConst c _) (tRel 1)) (tRel 0) =>
    type_sort a1 && type_sort a2 && const_shaped (iff_shape decls) decls c
  | tInd i _ [tRel 1; tRel 0] => ind_shaped Iff_shape decls i
  | _ => false
  end.

(** [forall (P : Prop) (p q : P), p = q].  Contexts [], [P],
    [p; P], [q; p; P]. *)
Definition proof_irrelevance_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sP) (tProd _ _ s2 (tRel 0) (tProd _ _ s3 (tRel 1)
      (tInd e _ [tRel 2; tRel 1; tRel 0]))) =>
    forallb prop_sort [sP; s1; s2; s3] && ind_shaped eq_shape decls e
  | _ => false
  end.

(** [forall (U : Type) (x y : U) (p q : x = y), p = q].  Contexts [],
    [U], [x; U], [y; x; U], [p; y; x; U], [q; p; y; x; U]. *)
Definition uip_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tRel 0) (tProd _ _ s3 (tRel 1)
      (tProd _ _ s4 (tInd e1 _ [tRel 2; tRel 1; tRel 0])
      (tProd _ _ s5 (tInd e2 _ [tRel 3; tRel 2; tRel 1])
        (tInd e3 _ [tInd e4 _ [tRel 4; tRel 3; tRel 2]; tRel 1; tRel 0]))))) =>
    forallb prop_sort [s1; s2; s3; s4; s5] && forallb (ind_shaped eq_shape decls) [e1; e2; e3; e4]
  | _ => false
  end.

(** [forall (U : Type) (x : U) (p : x = x), p = eq_refl x].  Contexts
    [], [U], [x; U], [p; x; U]. *)
Definition uip_refl_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tRel 0)
      (tProd _ _ s3 (tInd e1 _ [tRel 1; tRel 0; tRel 0])
        (tInd e2 _ [tInd e3 _ [tRel 2; tRel 1; tRel 1]; tRel 0; tConstruct e4 0 _ [tRel 2; tRel 1]]))) =>
    forallb prop_sort [s1; s2; s3] && forallb (ind_shaped eq_shape decls) [e1; e2; e3; e4]
  | _ => false
  end.

(** [forall (U : Type) (x : U) (P : x = x -> Prop), P (eq_refl x) ->
     forall p : x = x, P p], the premise [P (eq_refl x)] annotated as a
    proposition.  Contexts [], [U], [x; U], [P; x; U],
    [h; P; x; U] ([h] the premise), [p; h; P; x; U]. *)
Definition streicher_k_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tRel 0)
      (tProd _ _ s3 (tProd _ _ _ (tInd e1 _ [tRel 1; tRel 0; tRel 0]) (tSort sP))
      (tProd _ sh s4 (tApp _ _ a1 _ _ (tRel 0) (tConstruct e2 0 _ [tRel 2; tRel 1]))
      (tProd _ _ s5 (tInd e3 _ [tRel 3; tRel 2; tRel 2]) (tApp _ _ a2 _ _ (tRel 2) (tRel 0)))))) =>
    forallb prop_sort [s1; s2; s3; s4; s5; sP; sh] && type_sort a1 && type_sort a2 &&
    forallb (ind_shaped eq_shape decls) [e1; e2; e3]
  | _ => false
  end.

(** [forall P Q : Prop, (P <-> Q) -> P = Q].  Contexts [], [P],
    [Q; P], [H; Q; P]. *)
Definition propext_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sP) (tProd _ _ s2 (tSort sQ)
      (tProd _ _ s3 H (tInd e _ [tSort sR; tRel 2; tRel 1]))) =>
    forallb prop_sort [sP; sQ; sR; s1; s2; s3] && is_iff decls H && ind_shaped eq_shape decls e
  | _ => false
  end.

(** [forall (A : Type) (B : A -> Type) (f g : forall x : A, B x),
     (forall x, f x = g x) -> f = g], the types of [f] and [g] with the
    same sort annotations.  Contexts [], [A], [B; A], [f; B; A],
    [g; f; B; A], [H; g; f; B; A] ([H] the pointwise equality). *)
Definition funext_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tProd _ _ _ (tRel 0) (tSort _))
      (tProd _ _ s3 (tProd _ fA fB (tRel 1) (tApp _ _ af _ _ (tRel 1) (tRel 0)))
      (tProd _ _ s4 (tProd _ gA gB (tRel 2) (tApp _ _ ag _ _ (tRel 2) (tRel 0)))
      (tProd _ _ s5 (tProd _ _ s6 (tRel 3)
          (tInd e1 _ [tApp _ _ _ _ _ (tRel 3) (tRel 0); tApp _ _ a1 _ _ (tRel 2) (tRel 0);
                      tApp _ _ a2 _ _ (tRel 1) (tRel 0)]))
        (tInd e2 _ [tProd _ _ _ (tRel 4) (tApp _ _ _ _ _ (tRel 4) (tRel 0)); tRel 2; tRel 1]))))) =>
    forallb prop_sort [s1; s2; s3; s4; s5; s6] && forallb type_sort [fB; af; ag; a1; a2] &&
    (fA == gA) && (fB == gB) && forallb (ind_shaped eq_shape decls) [e1; e2]
  | _ => false
  end.

(** [Inductive or (A B : Prop) : Prop := or_introl : A -> or A B |
    or_intror : B -> or A B].  Parameters [B; A]; the constructors'
    arguments under [B; A]. *)
Definition or_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tSort sB |};
                      {| decl_body := None; decl_type := tSort sA |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None; decl_type := tRel 1 |}];
                                         cstr_indices := [] |};
                                      {| cstr_args := [{| decl_body := None; decl_type := tRel 0 |}];
                                         cstr_indices := [] |}] |}] |} =>
    forallb prop_sort [sA; sB; s]
  | _ => false
  end.

(** [Inductive False : Prop :=].  It only pins down the meaning of [~] in
    [classic_type]: the model does not need it, [P \/ (P -> R)] holds for
    every [R] under excluded middle. *)
Definition False_shape (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 0; ind_params := [];
       ind_bodies := [{| ind_sort := s; ind_indices := []; ind_ctors := [] |}] |} => prop_sort s
  | _ => false
  end.

(** [Definition not (A : Prop) : Prop := A -> False].  The body under
    [A]. *)
Definition not_shape (decls : global_declarations) (cb : constant_body) : bool :=
  match cb.(cst_body) with
  | Some (tLambda _ _ l (tSort sA) _ (tProd _ _ s (tRel 0) (tInd f _ []))) =>
    prop_sort sA && prop_sort s && type_sort l && ind_shaped False_shape decls f
  | _ => false
  end.

(** [~ P], where [P] is [tRel 0]: Rocq's [not P] or [P -> False]. *)
Definition is_not (decls : global_declarations) (t : term) : bool :=
  match t with
  | tApp _ _ a _ _ (tConst c _) (tRel 0) => type_sort a && const_shaped (not_shape decls) decls c
  | tProd _ _ s (tRel 0) (tInd f _ []) => prop_sort s && ind_shaped False_shape decls f
  | _ => false
  end.

(** [forall P : Prop, P \/ ~ P], admitted only when [em] is [true].
    Contexts [], [P]. *)
Definition classic_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sP) (tInd o _ [tRel 0; N]) =>
    prop_sort s1 && prop_sort sP && is_not decls N && ind_shaped or_shape decls o
  | _ => false
  end.

(** The axiom of choice [forall (A : Sort u), Nonempty A -> A] (Lean's
    [Classical.choice]; Rocq's [forall A : Type, inhabited A -> A]),
    admitted only when [ac] is [true].  Either the instance in [Type]
    ([A : Type@{u}], both codomains relevant), whose value in the model is
    a choice function, or the instance in a propositional sort ([A :
    SProp] in Lean's [Classical.choice.{0}]), a true proposition.  The
    premise [Nonempty A] is annotated as a proposition.  Contexts [], [A],
    [h; A] ([h] the premise). *)
Definition choice_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort sA) (tProd _ s2 s3 (tInd n _ [tRel 0]) (tRel 1)) =>
    prop_sort s2 && ind_shaped nonempty_shape decls n &&
    ((type_sort s1 && type_sort s3) || (prop_sort sA && prop_sort s1 && prop_sort s3))
  | _ => false
  end.

(** [Inductive ex (A : Type) (P : A -> Prop) : Prop := ex_intro : forall
    x : A, P x -> ex A P] when [ps] is [prop_sort], [Inductive sig (A :
    Type) (P : A -> Prop) : Type := exist : forall x : A, P x -> sig A P]
    when [ps] is [type_sort].  Parameters [P; A], the type of [P] under
    [A]; the fields [p; x] under [P; A], [p] under [x; P; A]. *)
Definition sigma_shape (ps : sort -> bool) (mdecl : mutual_inductive_body) : bool :=
  match mdecl with
  | {| ind_npars := 2;
       ind_params := [{| decl_body := None; decl_type := tProd _ _ _ (tRel 0) (tSort sP) |};
                      {| decl_body := None; decl_type := tSort _ |}];
       ind_bodies := [{| ind_sort := s; ind_indices := [];
                        ind_ctors := [{| cstr_args := [{| decl_body := None;
                                                          decl_type := tApp _ _ sa _ _ (tRel 1) (tRel 0) |};
                                                       {| decl_body := None; decl_type := tRel 1 |}];
                                         cstr_indices := [] |}] |}] |} =>
    ps s && prop_sort sP && type_sort sa
  | _ => false
  end.

Definition ex_shape : mutual_inductive_body -> bool := sigma_shape prop_sort.
Definition sig_shape : mutual_inductive_body -> bool := sigma_shape type_sort.

(** [forall (A : Type) (P : A -> Prop), (exists x, P x) -> {x : A | P x}]
    (Rocq's [constructive_indefinite_description], in [IndefiniteDescription]
    and [ClassicalEpsilon]), admitted only when [ac] is [true].  Contexts
    [], [A], [P; A] ([A] under it in the type of [P]), [h; P; A] ([h] the
    premise). *)
Definition indefinite_description_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tProd _ _ _ (tRel 0) (tSort sP))
      (tProd _ s3 s4 (tInd e _ [tRel 1; tRel 0]) (tInd g _ [tRel 2; tRel 1]))) =>
    forallb type_sort [s1; s2; s4] && forallb prop_sort [s3; sP] &&
    ind_shaped ex_shape decls e && ind_shaped sig_shape decls g
  | _ => false
  end.

(** [forall (A : Type) (P : A -> Prop), inhabited A ->
     {x : A | (exists x, P x) -> P x}] (Rocq's [epsilon_statement], in
    [Epsilon]), admitted only when [ac] is [true].  Contexts [], [A],
    [P; A] ([A] under it in the type of [P]), [h; P; A] ([h] the premise),
    [x; h; P; A] in the predicate of the [sig], [e; x; h; P; A] in the
    codomain of its implication. *)
Definition epsilon_type (decls : global_declarations) (T : term) : bool :=
  match T with
  | tProd _ _ s1 (tSort _) (tProd _ _ s2 (tProd _ _ sQ (tRel 0) (tSort sP))
      (tProd _ s3 s4 (tInd n _ [tRel 1])
        (tInd g _ [tRel 2; tLambda _ _ sL (tRel 2) _
                     (tProd _ _ s5 (tInd e _ [tRel 3; tRel 2]) (tApp _ _ sa _ _ (tRel 3) (tRel 1)))]))) =>
    forallb type_sort [s1; s2; s4; sQ; sL; sa] && forallb prop_sort [s3; sP; s5] &&
    ind_shaped nonempty_shape decls n && ind_shaped ex_shape decls e && ind_shaped sig_shape decls g
  | _ => false
  end.

(** The forms of the axiom of choice admitted with [ac]. *)
Definition choice_axiom_type (decls : global_declarations) (T : term) : bool :=
  choice_type decls T || indefinite_description_type decls T || epsilon_type decls T.

Definition safe_axiom_type (em ac : bool) (decls : global_declarations) (T : term) : bool :=
  proof_irrelevance_type decls T || uip_type decls T || uip_refl_type decls T ||
  streicher_k_type decls T || propext_type decls T || funext_type decls T ||
  (em && classic_type decls T) || (ac && choice_axiom_type decls T).

(** Every axiom has a safe type, read in the declarations before it. *)
Fixpoint safe_axioms_decls (em ac : bool) (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (_, ConstantDecl cb) :: rest =>
    (cb.(cst_body) = None -> safe_axiom_type em ac rest cb.(cst_type)) /\ safe_axioms_decls em ac rest
  | (_, InductiveDecl _) :: rest => safe_axioms_decls em ac rest
  end.

Definition safe_axioms (Σ : global_env) : Prop := safe_axioms_decls false false Σ.(declarations).

(** Safe axioms, excluded middle included. *)
Definition classical_safe_axioms (Σ : global_env) : Prop := safe_axioms_decls true false Σ.(declarations).

(** Safe axioms, excluded middle and the axiom of choice included. *)
Definition choice_safe_axioms (Σ : global_env) : Prop := safe_axioms_decls true true Σ.(declarations).

(** Inductive blocks that are variants: no constructor argument or index
    mentions the block, so no type is recursive and no two types of a block
    refer to each other.  They may be records with primitive projections. *)
Definition variant_ctor (kn : kername) (cdecl : constructor_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) /\
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Definition variant_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => Forall (variant_ctor kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

(** Inductive blocks whose types are all propositions may be recursive.  The
    [let]s of their constructors' arguments do not mention the block.  They
    may be [Finite], and recursion with an informative motive over them (as
    [Acc_rect] over [Acc]) is covered.  They may be records with primitive
    projections. *)
Definition prop_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

(** The arguments [T] of a constructor of a block [kn] in [Type], outermost
    first, [recs] the de Bruijn indices of the recursive arguments among
    those: an argument that mentions the block is recursive, and no later
    argument mentions it (this excludes arguments depending on an earlier
    recursive argument).  A recursive argument's type is [forall Δ, I pars
    idx] with [I] one of the block's types: strict positivity says that the
    domains of [Δ] and [idx] do not mention the block, [plain_decl] that it
    is a chain of products ending in an inductive type (so [Δ] has no
    [let]).  The parameters [pars] may be anything block-free:
    non-uniform parameters are allowed. *)
Fixpoint rec_args_ok (kn : kername) (recs : list nat) (T : list context_decl) : bool :=
  match T with
  | [] => true
  | d :: T =>
    forallb (fun i => noccur_between i 1 d.(decl_type) &&
                      option_default (noccur_between i 1) d.(decl_body) true) recs &&
    let isrec := match d.(decl_body) with
                 | None => negb (no_ind_occ kn d.(decl_type))
                 | Some _ => false
                 end in
    rec_args_ok kn (if isrec then 0 :: map S recs else map S recs) T
  end.

(** Inductive blocks whose types are all in [Type] (in any universes) may be
    recursive when their recursive arguments are as above.  The [let]s of
    their constructors' arguments do not mention the block.  They may be
    records with primitive projections. *)
Definition rel_block (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl =>
    Sort.is_propositional idecl.(ind_sort) = false /\
    Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                           cdecl.(cstr_args) /\
                         rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition supported_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  variant_decl kn mdecl \/ prop_block kn mdecl \/ rel_block kn mdecl.

(** Two features of the kernel's inductive types that the model does not
    cover, and that every supported block avoids:
    - positivity up to reduction ([pos_arg_red]): every assumption of a
      constructor either does not mention the block or is a telescope of
      products ending in an inductive type, which positivity reads without
      reducing it;
    - large elimination of a strict proposition whose data fields are
      determined by its indices ([check_sprop_elimination]): a strict
      proposition that eliminates into a non-propositional sort has only
      proofs as fields ([constructor_fields_are_proofs]). *)
Fixpoint prod_ind_shape (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => prod_ind_shape B
  | tInd _ _ _ => true
  | _ => false
  end.

(** A telescope whose [let]s do not mention the block and whose
    assumptions do not mention it or are products ending in an inductive
    type. *)
Definition plain_tel (kn : kername) (Δ : context) : Prop :=
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true /\
    (d.(decl_body) = None -> is_true (no_ind_occ kn d.(decl_type) || prod_ind_shape d.(decl_type)))) Δ.

(** The parameters do not mention the block (in a well-formed environment
    they cannot), and the constructors' arguments are as above. *)
Definition plain_positivity (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params) /\
  Forall (fun idecl => Forall (fun cdecl => plain_tel kn cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition sprop_elim_proofs (mdecl : mutual_inductive_body) : Prop :=
  Forall (fun idecl => idecl.(ind_sort) = sSProp ->
      forall s, Sort.is_propositional s = false -> is_allowed_ind_elimination idecl.(ind_kelim) s ->
      Forall (fun cdecl => constructor_fields_are_proofs cdecl) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Definition plain_decl (kn : kername) (mdecl : mutual_inductive_body) : Prop :=
  plain_positivity kn mdecl /\ sprop_elim_proofs mdecl.

Definition only_supported (Σ : global_env) : Prop :=
  Forall (fun d => match d.2 with
                   | InductiveDecl mdecl => supported_decl d.1 mdecl /\ plain_decl d.1 mdecl
                   | ConstantDecl _ => True end)
    Σ.(declarations).

Module Type ConsistencySig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
    @typing sprop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
    @typing prop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    @wf_ext cf structural_guard_checker Σ -> only_supported Σ.1 -> safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.

End ConsistencySig.

Module Type ConsistencyEMSig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
    @typing sprop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
    @typing prop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    @wf_ext cf structural_guard_checker Σ -> only_supported Σ.1 -> classical_safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.

End ConsistencyEMSig.

Module Type ConsistencyACSig.

  Axiom sprop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext sprop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
    @typing sprop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sSProp) sSProp (tSort sSProp) (tRel 0)) ->
    False.

  Axiom prop_consistency : forall (Σ : global_env_ext) na t,
    @wf_ext prop_checker_flags structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
    @typing prop_checker_flags structural_guard_checker Σ []
      t (tProd na (Sort.super sProp) sProp (tSort sProp) (tRel 0)) ->
    False.

  Axiom empty_inductive : forall {cf : checker_flags} (Σ : global_env_ext) ind u args t mdecl idecl,
    @wf_ext cf structural_guard_checker Σ -> only_supported Σ.1 -> choice_safe_axioms Σ.1 ->
    declared_inductive Σ.1 ind mdecl idecl -> idecl.(ind_ctors) = [] ->
    @typing cf structural_guard_checker Σ [] t (tInd ind u args) -> False.

End ConsistencyACSig.
