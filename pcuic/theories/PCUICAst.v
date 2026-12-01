(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool Morphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Export Primitive Universes BasicAst Environment Reflect.
From MetaRocq.Common Require NatLit.
From MetaRocq.Common Require Export StringLit.
From MetaRocq.Common Require EnvironmentTyping.
From MetaRocq.PCUIC Require Export PCUICPrimitive.
From Equations Require Import Equations.
(** * AST of the fully annotated calculus of inductive constructions

    Terms carry type and sort annotations. Applications are binary, while
    inductive and constructor nodes store their complete argument lists.
    [tUp] records explicit universe lifts; casts are absent. *)

Declare Scope pcuic.
Delimit Scope pcuic with pcuic.
Open Scope pcuic.

Create HintDb pcuic.

(** DO NOT USE firstorder, since the introduction of Ints and Floats, it became unusuable. *)
Ltac pcuicfo_gen tac :=
  simpl in *; intuition (simpl; intuition tac).

Tactic Notation "pcuicfo" := pcuicfo_gen auto.
Tactic Notation "pcuicfo" tactic(tac) := pcuicfo_gen tac.

(* This allows not relying on lemma names getting a length syntactic equality out of some type. *)
Class HasLen (A : Type) (x y : nat) := len : A -> x = y.

(** Note the use of a global reference to avoid capture. *)
Abbreviation length_of t := ltac:(let lemma := constr:(PCUICAst.len t) in exact lemma) (only parsing).


(* Defined here since BasicAst does not have access to universe instances.
  Parameterized by term types as they are not yet defined. *)
(** The annotation of ONE application node.  It is parameterised by [term] so
    that it can be used INSIDE [term], in the predicate's two spines, and it is
    instantiated as [app_annot] below. *)
#[local] Set Primitive Projections.
Record app_annot_ {term} := mk_app_annot {
  aa_name : aname ;
  aa_sdom : sort ;
  aa_scod : sort ;
  aa_dom : term ;
  aa_cod : term ;
  aa_arg : term }.
#[local] Unset Primitive Projections.
From MetaRocq.Utils Require Import MRNoConfusion.

Derive NoConfusion for app_annot_.
Arguments app_annot_ : clear implicits.
Arguments mk_app_annot {_}.

(** In [tApp na sA sB A B f a] the codomain [B] lives under ONE binder and the
    domain and the argument do not, so an operation indexed by a de Bruijn
    depth reaches an annotation at two different depths.  Universe-level
    operations do not shift, and they also have to reach the two sorts. *)
Definition map_annot_k {term term'} (f : nat -> term -> term') (k : nat)
    (a : app_annot_ term) : app_annot_ term' :=
  {| aa_name := a.(aa_name); aa_sdom := a.(aa_sdom); aa_scod := a.(aa_scod);
     aa_dom := f k a.(aa_dom); aa_cod := f (S k) a.(aa_cod);
     aa_arg := f k a.(aa_arg) |}.

Definition map_annot_su {term term'} (fs : sort -> sort) (f : term -> term')
    (a : app_annot_ term) : app_annot_ term' :=
  {| aa_name := a.(aa_name); aa_sdom := fs a.(aa_sdom); aa_scod := fs a.(aa_scod);
     aa_dom := f a.(aa_dom); aa_cod := f a.(aa_cod); aa_arg := f a.(aa_arg) |}.

Definition test_annot_k {term} (f : nat -> term -> bool) (k : nat)
    (a : app_annot_ term) : bool :=
  f k a.(aa_dom) && f (S k) a.(aa_cod) && f k a.(aa_arg).

Definition test_annot_ku {term} (fs : nat -> sort -> bool) (f : nat -> term -> bool)
    (k : nat) (a : app_annot_ term) : bool :=
  fs k a.(aa_sdom) && fs k a.(aa_scod)
  && f k a.(aa_dom) && f k a.(aa_cod) && f k a.(aa_arg).

Record predicate {term} := mk_predicate {
  pparams : list term; (* The parameters of the scrutinee's type *)
  pindices : list term;
    (* The indices of the scrutinee's type.  They are part of the syntax, as
       for Lean's recursors, so that reduction can read them off the term
       instead of a typing derivation.  Both lists are plain terms: the
       scrutinee is typed at [tInd ci.(ci_ind) puinst (pparams ++ pindices)],
       a FULLY APPLIED inductive type, whose arguments carry no annotation
       because the declaration supplies the telescope they run along. *)
  psort : sort;
    (* The sort of [preturn].  [type_Case] speaks about it, so the node
       carries it. *)
  puinst : Instance.t; (* The universe instance *)
  pcontext : list (context_decl sort term);
    (* The predicate context,
    initially built from params and puinst *)
  preturn : term; (* The return type *) }.
(* Scheme All for predicate. *)
Derive NoConfusion for predicate.
Arguments predicate : clear implicits.
Arguments mk_predicate {_}.

Section map_predicate.
  Context {term term' : Type}.
  Context (uf : Instance.t -> Instance.t).
  Context (sortf : sort -> sort).
  Context (paramf : term -> term').
  Context (preturnf : term -> term').
  Context (pcontextf : list (context_decl sort term) -> list (context_decl sort term')).

  Definition map_predicate (p : predicate term) :=
    {| pparams := map paramf p.(pparams);
        pindices := map paramf p.(pindices);
        psort := sortf p.(psort);
        puinst := uf p.(puinst);
        pcontext := pcontextf p.(pcontext);
        preturn := preturnf p.(preturn) |}.

  Lemma map_pparams (p : predicate term) :
    map paramf (pparams p) = pparams (map_predicate p).
  Proof using Type. reflexivity. Qed.

  Lemma map_pindices (p : predicate term) :
    map paramf (pindices p) = pindices (map_predicate p).
  Proof using Type. reflexivity. Qed.

  Lemma map_preturn (p : predicate term) :
    preturnf (preturn p) = preturn (map_predicate p).
  Proof using Type. reflexivity. Qed.

  Lemma map_pcontext (p : predicate term) :
    pcontextf (pcontext p) = pcontext (map_predicate p).
  Proof using Type. reflexivity. Qed.

  Lemma map_puinst (p : predicate term) :
    uf (puinst p) = puinst (map_predicate p).
  Proof using Type. reflexivity. Qed.

End map_predicate.

Definition shiftf {A B} (f : nat -> A -> B) k := (fun k' => f (k' + k)).

Section map_predicate_k.
  Context {term : Type}.
  Context (uf : Instance.t -> Instance.t).
  Context (f : nat -> term -> term).

  Definition map_predicate_k k (p : predicate term) :=
    {| pparams := map (f k) p.(pparams);
        pindices := map (f k) p.(pindices);
        psort := p.(psort);
        puinst := uf p.(puinst);
        pcontext := p.(pcontext);
        preturn := f (#|p.(pcontext)| + k) p.(preturn) |}.

  Lemma map_k_pparams k (p : predicate term) :
    map (f k) (pparams p) = pparams (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_pindices k (p : predicate term) :
    map (f k) (pindices p) = pindices (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_preturn k (p : predicate term) :
    f (#|p.(pcontext)| + k) (preturn p) = preturn (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_pcontext k (p : predicate term) :
    (pcontext p) = pcontext (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_puinst k (p : predicate term) :
    uf (puinst p) = puinst (map_predicate_k k p).
  Proof using Type. reflexivity. Qed.

  Definition test_predicate (instp : Instance.t -> bool) (p : term -> bool)
    (pred : predicate term) :=
    instp pred.(puinst)
    && forallb p pred.(pparams)
    && forallb p pred.(pindices) &&
    test_context p pred.(pcontext) && p pred.(preturn).

  Definition test_predicate_k (instp : Instance.t -> bool)
    (p : nat -> term -> bool) k (pred : predicate term) :=
    instp pred.(puinst)
    && forallb (p k) pred.(pparams)
    && forallb (p k) pred.(pindices) &&
    test_context_k p #|pred.(pparams)| pred.(pcontext) &&
    p (#|pred.(pcontext)| + k) pred.(preturn).

  Definition test_predicate_ku (instp : nat -> Instance.t -> bool)
    (sortp : nat -> sort -> bool)
    (p : nat -> term -> bool) k (pred : predicate term) :=
    instp k pred.(puinst) && sortp k pred.(psort)
    && forallb (p k) pred.(pparams)
    && forallb (p k) pred.(pindices) &&
    test_context (p #|pred.(puinst)|) pred.(pcontext) &&
    p k pred.(preturn).

End map_predicate_k.

Section Branch.
  Context {term : Type}.
  (* Parameterized by term types as they are not yet defined. *)
  Record branch := mk_branch {
    bcontext : list (context_decl sort term);
    (* Context of binders of the branch, including lets.
       This context is open w.r.t. to an instance of the parameters of the inductive type only,
       it is NOT subject to substitution/lifting
      *)
    bbody : term; (* The branch body *) }.
  Derive NoConfusion for branch.

  Definition string_of_branch (f : term -> string) (b : branch) :=
  "([" ^ String.concat "," (map (string_of_name ∘ binder_name ∘ decl_name) (bcontext b)) ^ "], "
  ^ f (bbody b) ^ ")".

  Definition pretty_string_of_branch (f : term -> string) (b : branch) :=
    String.concat " " (map (string_of_name ∘ binder_name ∘ decl_name) (bcontext b)) ^ " => " ^ f (bbody b).

  Definition test_branch (pctx : term -> bool) (p : term -> bool) (b : branch) :=
    test_context pctx b.(bcontext) && p b.(bbody).

  Definition test_branch_k (pred : predicate term) (p : nat -> term -> bool) k (b : branch) :=
    test_context_k p #|pred.(pparams)| b.(bcontext) && p (#|b.(bcontext)| + k) b.(bbody).

End Branch.
(* Scheme All for branch. *)
Arguments branch : clear implicits.

Section map_branch.
  Context {term term' : Type}.
  Context (f : term -> term').
  Context (g : list (BasicAst.context_decl sort term) -> list (BasicAst.context_decl sort term')).

  Definition map_branch (b : branch term) :=
  {| bcontext := g b.(bcontext);
      bbody := f b.(bbody) |}.

  Lemma map_bbody (b : branch term) :
    f (bbody b) = bbody (map_branch b).
  Proof using Type. reflexivity. Qed.

  Lemma map_bcontext (b : branch term) :
    g (bcontext b) = bcontext (map_branch b).
  Proof using Type. reflexivity. Qed.
End map_branch.

Definition map_branches {term B} (f : term -> B) h l := List.map (map_branch f h) l.

Section map_branch_k.
  Context {term term' : Type}.
  Context (f : nat -> term -> term').
  Context (g : list (BasicAst.context_decl sort term) -> list (BasicAst.context_decl sort term')).
  Definition map_branch_k k (b : branch term) :=
  {| bcontext := g b.(bcontext);
     bbody := f (#|b.(bcontext)| + k) b.(bbody) |}.

  Lemma map_k_bbody k (b : branch term) :
    f (#|b.(bcontext)| + k) (bbody b) = bbody (map_branch_k k b).
  Proof using Type. reflexivity. Qed.

  Lemma map_k_bcontext k (b : branch term) :
    g (bcontext b) = bcontext (map_branch_k k b).
  Proof using Type. reflexivity. Qed.
End map_branch_k.

Abbreviation map_branches_k f h k brs :=
  (List.map (map_branch_k f h k) brs).

Abbreviation test_branches_k p test k brs :=
  (List.forallb (test_branch_k p test k) brs).

#[warning="-register-all"] Inductive term :=
| tRel (n : nat)
| tVar (i : ident) (* For free variables (e.g. in a goal) *)
| tEvar (n : nat) (l : list term)
| tSort (u : sort)
| tUp (s s' : sort) (A : term)
  (* [tUp s s' A] is the code [A : tSort s] seen as a code of [tSort s'], for
     [leq_sort s s'] (explicit universe lift; see TO_REVIEW 1.12).  Both sorts
     are on the node, so its type and its premise's type are functions of the
     node.  It binds nothing. *)
(** Fully annotated binders and elimination.  Every variable that occurs in a
    node's TYPE occurs in the node itself, so the type of a term is a function
    of the term and uniqueness of typing is immediate.  The duplicated data is
    compared up to conversion, and the sorts up to [eq_sort], by the
    congruence rules of [convSpec0]. *)
| tProd (na : aname) (sA sB : sort) (A B : term)
| tLambda (na : aname) (sA sB : sort) (A B t : term)
  (* [tLambda na sA sB A B t] has type [tProd na sA sB A B] *)
| tLetIn (na : aname) (sB : sort) (b B t T : term)
  (* let na := b : B in t, of type [T {0 := b}] *)
| tApp (na : aname) (sA sB : sort) (A B : term) (u v : term)
  (* [tApp na sA sB A B f a] has type [B {0 := a}] *)
| tConst (k : kername) (ui : Instance.t)
(** Fully applied inductive types and constructors.  [tInd ind ui args] carries
    the parameters and the indices of the type it denotes, so its type is
    [tSort (ind_sort@[ui])]; [tConstruct ind n ui args] carries the parameters
    and the constructor's own arguments, so its type is a [tInd] node.  The
    arguments are PLAIN terms and not a spine of annotated application nodes:
    the declaration supplies the telescope they run along, so the node's type
    is a function of the node without an annotation.  Nothing applies such a
    node any further, which is what makes the representation unique, and it is
    also what lets iota read a constructor's arguments off the term instead of
    decomposing a spine. *)
| tInd (ind : inductive) (ui : Instance.t) (args : list term)
| tConstruct (ind : inductive) (n : nat) (ui : Instance.t) (args : list term)
| tCase (indn : case_info) (p : predicate term) (c : term) (brs : list (branch term))
| tProj (p : projection) (ui : Instance.t) (params : list term)
    (s : sort) (c : term)
  (* [s] is the sort of the instantiated projection type, which [type_Proj]
     speaks about. *)
| tFix (mfix : mfixpoint sort term) (idx : nat)
| tCoFix (mfix : mfixpoint sort term) (idx : nat)
| tPrim (prim : prim_val term)
| tUpA (T : term) (s' : sort) (f : term)
  (* [tUpA T s' f] is the arity lift (TO_REVIEW notes 87 and 88): for [f : T]
     with [T = Π Δ. tSort s] a syntactic arity with at least one binder and
     [leq_sort s s'], it has type [arity_up T s' = Π Δ. tSort s'].  Its empty
     telescope instance is [tUp s s' f].  It binds nothing.  Its position after the primitive constructor is kept so that
     positional patterns on earlier constructors keep their meaning. *)
| tNat (ind : inductive) (value : NatLit.natlit)
  (* [tStr names payload expansion] is a string literal, whose code points
     are [payload].  It stands for [String.ofList [Char.ofNat c1; ...]], whose
     globals are [names].  The node carries that expansion with its
     annotations: the Template node, which erases them, determines it up to
     them ([PCUICStringLiteral]). *)
| tStr (names : string_names) (payload : string_payload) (expansion : term).

Derive NoConfusion for term.

Abbreviation prim_val := (prim_val term).

Abbreviation tInt i := (tPrim (_; primIntModel i)) (only parsing).
Abbreviation tFloat f := (tPrim (_; primFloatModel f)) (only parsing).
Abbreviation tString s := (tPrim (_; primStringModel s)) (only parsing).

(** An application SPINE is no longer a list of arguments: each node carries
    its own annotation, so a spine is a list of annotated arguments.  This is
    the shape change the annotation forces on every spine lemma. *)
Abbreviation app_annot := (app_annot_ term).

(** One application node, built from its annotation.  Every spine lemma in the
    tree speaks through this rather than through the seven-field constructor. *)
Definition mkApp (u : app_annot) (t : term) : term :=
  tApp u.(aa_name) u.(aa_sdom) u.(aa_scod) u.(aa_dom) u.(aa_cod) t u.(aa_arg).

Fixpoint mkApps t us :=
  match us with
  | nil => t
  | u :: us => mkApps (mkApp u t) us
  end.

(** Arity lifts (TO_REVIEW notes 87 and 88).  [arity_concl T] is the sort
    concluding the syntactic arity [T]; [arity_up T s'] replaces it by
    [tSort s'] and recomputes the product sorts stored on the way;
    [up_at T s' f] lifts [f : T] to [arity_up T s'], as [tUp] when [T] is a
    sort and as [tUpA] otherwise. *)
Fixpoint arity_concl (T : term) : option sort :=
  match T with
  | tSort s => Some s
  | tProd _ _ _ _ B => arity_concl B
  | _ => None
  end.

Fixpoint arity_up_sort (T : term) (s' : sort) : sort :=
  match T with
  | tProd _ sA _ _ B => Sort.sort_of_product sA (arity_up_sort B s')
  | _ => Sort.super s'
  end.

Fixpoint arity_up (T : term) (s' : sort) : term :=
  match T with
  | tProd na sA _ A B => tProd na sA (arity_up_sort B s') A (arity_up B s')
  | _ => tSort s'
  end.

(** [arity_relevant T]: [T] is a syntactic arity none of whose stored
    codomain sorts is propositional (TO_REVIEW note 112).  The typing rule of
    the arity lift compares the stored sorts with this test: [arity_up]
    recomputes them, never to a propositional sort, so a lift along an arity
    with a propositional stored sort would change the kind of a product. *)
Fixpoint arity_relevant (T : term) : bool :=
  match T with
  | tSort _ => true
  | tProd _ _ sB _ B => negb (Sort.is_propositional sB) && arity_relevant B
  | _ => false
  end.

Definition up_at (T : term) (s' : sort) (f : term) : term :=
  match T with
  | tSort s => tUp s s' f
  | _ => tUpA T s' f
  end.

Definition isApp t :=
  match t with
  | tApp _ _ _ _ _ _ _ => true
  | _ => false
  end.

Definition isLambda t :=
  match t with
  | tLambda _ _ _ _ _ _ => true
  | _ => false
  end.

Lemma isLambda_inv t : isLambda t ->
  exists na sA sB ty cod bod, t = tLambda na sA sB ty cod bod.
Proof. destruct t => //; intros _; do 6 eexists; reflexivity. Qed.

(** Basic operations on the AST: lifting, substitution and tests for variable occurrences. *)

Fixpoint lift n k t : term :=
  match t with
  | tRel i => tRel (if Nat.leb k i then (n + i) else i)
  | tEvar ev args => tEvar ev (List.map (lift n k) args)
  | tUp s s' A => tUp s s' (lift n k A)
  | tUpA T s' f => tUpA (lift n k T) s' (lift n k f)
  | tLambda na sA sB T C M =>
      tLambda na sA sB (lift n k T) (lift n (S k) C) (lift n (S k) M)
  | tApp na sA sB A B u v =>
      tApp na sA sB (lift n k A) (lift n (S k) B) (lift n k u) (lift n k v)
  | tProd na sA sB A B => tProd na sA sB (lift n k A) (lift n (S k) B)
  | tLetIn na sB b t b' T =>
      tLetIn na sB (lift n k b) (lift n k t) (lift n (S k) b') (lift n (S k) T)
  | tCase ind p c brs =>
    let p' := map_predicate_k id (lift n) k p in
    let brs' := map_branches_k (lift n) id k brs in
    tCase ind p' (lift n k c) brs'
  | tInd ind ui args => tInd ind ui (List.map (lift n k) args)
  | tConstruct ind c ui args => tConstruct ind c ui (List.map (lift n k) args)
  | tStr names p e => tStr names p (lift n k e)
  | tProj p ui pars s c => tProj p ui (List.map (lift n k) pars) s (lift n k c)
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (lift n k) (lift n k')) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (lift n k) (lift n k')) mfix in
    tCoFix mfix' idx
  | tPrim p => tPrim (map_prim (lift n k) p)
  | x => x
  end.

Abbreviation lift0 n := (lift n 0).

(** Parallel substitution: it assumes that all terms in the substitution live in the
    same context *)

Fixpoint subst s k u :=
  match u with
  | tRel n =>
    if Nat.leb k n then
      match nth_error s (n - k) with
      | Some b => lift0 k b
      | None => tRel (n - List.length s)
      end
    else tRel n
  | tEvar ev args => tEvar ev (List.map (subst s k) args)
  | tUp s0 s1 A => tUp s0 s1 (subst s k A)
  | tUpA T s1 f => tUpA (subst s k T) s1 (subst s k f)
  | tLambda na sA sB T C M =>
      tLambda na sA sB (subst s k T) (subst s (S k) C) (subst s (S k) M)
  | tApp na sA sB A B u v =>
      tApp na sA sB (subst s k A) (subst s (S k) B) (subst s k u) (subst s k v)
  | tProd na sA sB A B => tProd na sA sB (subst s k A) (subst s (S k) B)
  | tLetIn na sB b ty b' T =>
      tLetIn na sB (subst s k b) (subst s k ty) (subst s (S k) b')
        (subst s (S k) T)
  | tCase ind p c brs =>
    let p' := map_predicate_k id (subst s) k p in
    let brs' := map_branches_k (subst s) id k brs in
    tCase ind p' (subst s k c) brs'
  | tInd ind ui args => tInd ind ui (List.map (subst s k) args)
  | tConstruct ind c ui args => tConstruct ind c ui (List.map (subst s k) args)
  | tStr names p e => tStr names p (subst s k e)
  | tProj p ui pars sp c => tProj p ui (List.map (subst s k) pars) sp (subst s k c)
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (subst s k) (subst s k')) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    let mfix' := List.map (map_def (subst s k) (subst s k')) mfix in
    tCoFix mfix' idx
  | tPrim p => tPrim (map_prim (subst s k) p)
  | x => x
  end.

(** Substitutes [t1 ; .. ; tn] in u for [Rel 0; .. Rel (n-1)] *in parallel* *)
Abbreviation subst0 t := (subst t 0).
Definition subst1 t k u := subst [t] k u.
Abbreviation subst10 t := (subst1 t 0).
Set Warnings "-postfix-notation-not-level-1".
Notation "M { j := N }" := (subst1 N j M) (at level 10, right associativity).

Fixpoint closedn k (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k
  | tEvar ev args => List.forallb (closedn k) args
  | tUp _ _ A => closedn k A
  | tUpA T _ f => closedn k T && closedn k f
  | tProd _ _ _ T M => closedn k T && closedn (S k) M
  | tLambda _ _ _ T C M => closedn k T && closedn (S k) C && closedn (S k) M
  | tApp _ _ _ A B u v =>
      closedn k A && closedn (S k) B && closedn k u && closedn k v
  | tLetIn na _ b t b' T =>
      closedn k b && closedn k t && closedn (S k) b' && closedn (S k) T
  | tCase ind p c brs =>
    let p' := test_predicate_k (fun _ => true) closedn k p in
    let brs' := test_branches_k p closedn k brs in
    p' && closedn k c && brs'
  | tInd _ _ args => forallb (closedn k) args
  | tConstruct _ _ _ args => forallb (closedn k) args
  | tStr _ _ e => closedn k e
  | tProj p _ pars _ c => forallb (closedn k) pars && closedn k c
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (closedn k) (closedn k')) mfix
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (closedn k) (closedn k')) mfix
  | tPrim p => test_prim (closedn k) p
  | _ => true
  end.

Section fix_test.

Variable test : term -> bool.

Fixpoint test_context_nlict (bcontext : list (context_decl sort term)) :=
  match bcontext with
  | nil => true
  | d :: bcontext => test_context_nlict bcontext &&
                     test (decl_type d) && match decl_body d with Some _ => false | None => true end
  end.

End fix_test.

Definition test_branch_nlict test b :=
  test_context_nlict test (bcontext b) && test (bbody b).

Definition test_branches_nlict test brs :=
  forallb (test_branch_nlict test) brs.

Fixpoint nlict (t : term) : bool :=
  match t with
  | tEvar ev args => List.forallb nlict args
  | tUp _ _ A => nlict A
  | tUpA T _ f => nlict T && nlict f
  | tProd _ _ _ T M => nlict T && nlict M
  | tLambda _ _ _ T C M => nlict T && nlict C && nlict M
  | tApp _ _ _ A B u v => nlict A && nlict B && nlict u && nlict v
  | tLetIn na _ b t b' T => nlict b && nlict t && nlict b' && nlict T
  | tCase ind p c brs =>
    let p' := test_predicate_k (fun _ => true) (fun _ => nlict) 0 p in
    let brs' := test_branches_nlict nlict brs in
    p' && nlict c && brs'
  | tInd _ _ args => forallb nlict args
  | tConstruct _ _ _ args => forallb nlict args
  | tStr _ _ e => nlict e
  | tProj p _ pars _ c => forallb nlict pars && nlict c
  | tFix mfix idx =>
    List.forallb (test_def nlict nlict) mfix
  | tCoFix mfix idx =>
    List.forallb (test_def nlict nlict) mfix
  | tPrim p => test_prim nlict p
  | _ => true
  end.

Abbreviation closed t := (closedn 0 t).
Abbreviation closed_decl n := (test_decl (closedn n)).
Abbreviation closedn_ctx := (test_context_k closedn).
Abbreviation closed_ctx := (closedn_ctx 0).

Fixpoint noccur_between k n (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k || Nat.leb (k + n) i
  | tEvar ev args => List.forallb (noccur_between k n) args
  | tUp _ _ A => noccur_between k n A
  | tUpA T _ f => noccur_between k n T && noccur_between k n f
  | tProd _ _ _ T M => noccur_between k n T && noccur_between (S k) n M
  | tLambda _ _ _ T C M =>
      noccur_between k n T && noccur_between (S k) n C && noccur_between (S k) n M
  | tApp _ _ _ A B u v =>
      noccur_between k n A && noccur_between (S k) n B
      && noccur_between k n u && noccur_between k n v
  | tLetIn na _ b t b' T =>
      noccur_between k n b && noccur_between k n t
      && noccur_between (S k) n b' && noccur_between (S k) n T
  | tCase ind p c brs =>
    let p' := test_predicate_k (fun _ => true) (fun k' => noccur_between k' n) k p in
    let brs' := test_branches_k p (fun k => noccur_between k n) k brs in
    p' && noccur_between k n c && brs'
  | tInd _ _ args => forallb (noccur_between k n) args
  | tConstruct _ _ _ args => forallb (noccur_between k n) args
  | tStr _ _ e => noccur_between k n e
  | tProj p _ pars _ c => forallb (noccur_between k n) pars && noccur_between k n c
  | tFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
  | tCoFix mfix idx =>
    let k' := List.length mfix + k in
    List.forallb (test_def (noccur_between k n) (noccur_between k' n)) mfix
  | tPrim p => test_prim (noccur_between k n) p
  | _ => true
  end.

(** * Universe substitution

  Substitution of universe levels for universe level variables, used to
  implement universe polymorphism. *)

#[global]
Instance subst_instance_constr : UnivSubst term :=
  fix subst_instance_constr u c {struct c} : term :=
  match c with
  | tRel _ | tVar _ | tNat _ _ => c
  | tStr n p e => tStr n p (subst_instance_constr u e)
  | tEvar ev args => tEvar ev (List.map (subst_instance_constr u) args)
  | tUp s s' A => tUp (subst_instance_sort u s) (subst_instance_sort u s') (subst_instance_constr u A)
  | tUpA T s' f => tUpA (subst_instance_constr u T) (subst_instance_sort u s') (subst_instance_constr u f)
  | tSort s => tSort (subst_instance_sort u s)
  | tConst c u' => tConst c (subst_instance_instance u u')
  | tInd i u' args =>
      tInd i (subst_instance_instance u u') (List.map (subst_instance_constr u) args)
  | tConstruct ind k u' args =>
      tConstruct ind k (subst_instance_instance u u')
        (List.map (subst_instance_constr u) args)
  | tLambda na sA sB T C M =>
      tLambda na (subst_instance_sort u sA) (subst_instance_sort u sB)
        (subst_instance_constr u T) (subst_instance_constr u C)
        (subst_instance_constr u M)
  | tApp na sA sB A B f v =>
      tApp na (subst_instance_sort u sA) (subst_instance_sort u sB)
        (subst_instance_constr u A) (subst_instance_constr u B)
        (subst_instance_constr u f) (subst_instance_constr u v)
  | tProd na sA sB A B =>
      tProd na (subst_instance_sort u sA) (subst_instance_sort u sB)
        (subst_instance_constr u A) (subst_instance_constr u B)
  | tLetIn na sB b ty b' T =>
      tLetIn na (subst_instance_sort u sB)
        (subst_instance_constr u b) (subst_instance_constr u ty)
        (subst_instance_constr u b') (subst_instance_constr u T)
  | tCase ind p c brs =>
    let p' := map_predicate (subst_instance_instance u) (subst_instance_sort u)
                (subst_instance_constr u) (subst_instance_constr u) id p in
    let brs' := List.map (map_branch (subst_instance_constr u) id) brs in
    tCase ind p' (subst_instance_constr u c) brs'
  | tProj p ui pars s c =>
      tProj p (subst_instance_instance u ui)
        (List.map (subst_instance_constr u) pars)
        (subst_instance_sort u s) (subst_instance_constr u c)
  (* A definition's [dsort] is the sort of its [dtype], so it moves under a
     universe instance along with the type: [map_def_su], not [map_def], for
     the reason [subst_instance_decl] is [map_decl_su]. *)
  | tFix mfix idx =>
    let mfix' := List.map (map_def_su (subst_instance_sort u)
                             (subst_instance_constr u) (subst_instance_constr u)) mfix in
    tFix mfix' idx
  | tCoFix mfix idx =>
    let mfix' := List.map (map_def_su (subst_instance_sort u)
                             (subst_instance_constr u) (subst_instance_constr u)) mfix in
    tCoFix mfix' idx
  | tPrim p => tPrim (mapu_prim (subst_instance_universe u) (subst_instance_constr u) p)
  end.

#[global]
Instance subst_instance_annot : UnivSubst app_annot :=
  fun u => map_annot_su (subst_instance_sort u) (subst_instance_constr u).

(** [map_def_su] counterparts of the [map_def] specifications of
    [Common.BasicAst].  A universe instance moves a definition's recorded sort
    while lifting, substitution, renaming and instantiation leave it alone, so
    every lemma that commutes one of those with [subst_instance] now meets
    [map_def_su] on one side of the equation and [map_def] on the other. *)
Lemma map_def_su_eq_spec {S S' A B} (fs fs' : S -> S') (f f' g g' : A -> B)
    (x : def S A) :
  fs (dsort x) = fs' (dsort x) ->
  f (dtype x) = g (dtype x) ->
  f' (dbody x) = g' (dbody x) ->
  map_def_su fs f f' x = map_def_su fs' g g' x.
Proof. intros. unfold map_def_su; f_equal; auto. Qed.

Lemma map_def_su_map_def {S S' A B C} (fs : S -> S') (f f' : B -> C)
    (g g' : A -> B) (d : def S A) :
  map_def_su fs f f' (map_def g g' d) = map_def_su fs (f ∘ g) (f' ∘ g') d.
Proof. destruct d; reflexivity. Qed.

Lemma map_def_map_def_su {S S' A B C} (fs : S -> S') (f f' : B -> C)
    (g g' : A -> B) (d : def S A) :
  map_def f f' (map_def_su fs g g' d) = map_def_su fs (f ∘ g) (f' ∘ g') d.
Proof. destruct d; reflexivity. Qed.

(** Tests that the term is closed over [k] universe variables *)
Fixpoint closedu (k : nat) (t : term) : bool :=
  match t with
  | tSort s => closedu_sort k s
  | tInd _ u args => closedu_instance k u && forallb (closedu k) args
  | tConstruct _ _ u args => closedu_instance k u && forallb (closedu k) args
  | tConst _ u => closedu_instance k u
  | tStr _ _ e => closedu k e
  | tRel i => true
  | tEvar ev args => forallb (closedu k) args
  | tUp s s' A => closedu_sort k s && closedu_sort k s' && closedu k A
  | tUpA T s' f => closedu k T && closedu_sort k s' && closedu k f
  | tProd _ sA sB T M =>
      closedu_sort k sA && closedu_sort k sB && closedu k T && closedu k M
  | tLambda _ sA sB T C M =>
      closedu_sort k sA && closedu_sort k sB
      && closedu k T && closedu k C && closedu k M
  | tApp _ sA sB A B u v =>
      closedu_sort k sA && closedu_sort k sB
      && closedu k A && closedu k B && closedu k u && closedu k v
  | tLetIn na sB b t b' T =>
      closedu_sort k sB
      && closedu k b && closedu k t && closedu k b' && closedu k T
  | tCase ind p c brs =>
    let p' := test_predicate_ku closedu_instance closedu_sort closedu k p in
    let brs' := forallb (test_branch (closedu #|p.(puinst)|) (closedu k)) brs in
    p' && closedu k c && brs'
  | tProj p ui pars s c =>
      closedu_instance k ui && closedu_sort k s
      && forallb (closedu k) pars && closedu k c
  (* A definition RECORDS the sort of its type, so that sort is one of the
     term's universes and is tested here, exactly as the sorts of the binder
     nodes above are.  Lifting and substitution ignore it, since a sort has no
     de Bruijn variables, which is why [closedn] and [noccur_between] use plain
     [test_def]. *)
  | tFix mfix idx =>
    forallb (fun d => closedu_sort k d.(dsort)
                      && test_def (closedu k) (closedu k) d) mfix
  | tCoFix mfix idx =>
    forallb (fun d => closedu_sort k d.(dsort)
                      && test_def (closedu k) (closedu k) d) mfix
  | tPrim p => test_primu (closedu_universe k) (closedu k) p
  | _ => true
  end.

(** Tests that no inductive type, constructor, case or projection of the block
    named [kn] occurs in the term.  A fully applied [tInd] cannot be built by
    substituting a head into an application spine, so a constructor's type names
    its own block instead of binding it in a context of arities, and
    [no_ind_occ] is what states the absence of such a reference where
    [noccur_between] used to. *)
(** Positivity inspects computational syntax: type caches and case-context
    annotations removed by translation to Template do not contribute occurrences.
    Case inversion indices retained by translation are inspected. *)
Fixpoint no_ind_occ (kn : kername) (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => true
  | tNat ind _ => negb (kn == ind.(inductive_mind))
  | tStr n _ e => forallb (fun k => negb (kn == k)) (string_names_blocks n) && no_ind_occ kn e
  | tEvar ev args => forallb (no_ind_occ kn) args
  | tUp _ _ A => no_ind_occ kn A
  | tUpA _ _ f => no_ind_occ kn f (* the arity is an annotation, as at [tApp] *)
  | tProd _ _ _ A B => no_ind_occ kn A && no_ind_occ kn B
  | tLambda _ _ _ A _ t => no_ind_occ kn A && no_ind_occ kn t
  | tLetIn _ _ b B t _ =>
      no_ind_occ kn b && no_ind_occ kn B && no_ind_occ kn t
  | tApp _ _ _ _ _ u v => no_ind_occ kn u && no_ind_occ kn v
  | tInd ind _ args =>
      negb (kn == ind.(inductive_mind)) && forallb (no_ind_occ kn) args
  | tConstruct ind _ _ args =>
      negb (kn == ind.(inductive_mind)) && forallb (no_ind_occ kn) args
  | tCase ci p c brs =>
      negb (kn == ci.(ci_ind).(inductive_mind))
      && forallb (no_ind_occ kn) p.(pparams) && forallb (no_ind_occ kn) p.(pindices)
      && no_ind_occ kn p.(preturn)
      && no_ind_occ kn c && forallb (fun b => no_ind_occ kn b.(bbody)) brs
  | tProj p _ _ _ c =>
      negb (kn == p.(proj_ind).(inductive_mind)) && no_ind_occ kn c
  | tFix mfix _ => forallb (test_def (no_ind_occ kn) (no_ind_occ kn)) mfix
  | tCoFix mfix _ => forallb (test_def (no_ind_occ kn) (no_ind_occ kn)) mfix
  | tPrim p => test_prim (no_ind_occ kn) p
  end.

Fixpoint all_ind_occ (P : kername -> bool) (t : term) : bool :=
  match t with
  | tRel _ | tVar _ | tSort _ | tConst _ _ => true
  | tNat ind _ => P ind.(inductive_mind)
  | tStr n _ e => forallb P (string_names_blocks n) && all_ind_occ P e
  | tEvar ev args => forallb (all_ind_occ P) args
  | tProd _ _ _ A B => all_ind_occ P A && all_ind_occ P B
  | tLambda _ _ _ A _ t => all_ind_occ P A && all_ind_occ P t
  | tLetIn _ _ b B t _ =>
      all_ind_occ P b && all_ind_occ P B && all_ind_occ P t
  | tApp _ _ _ _ _ u v => all_ind_occ P u && all_ind_occ P v
  | tInd ind _ args => P ind.(inductive_mind) && forallb (all_ind_occ P) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (all_ind_occ P) args
  | tCase ci p c brs =>
      P ci.(ci_ind).(inductive_mind)
      && forallb (all_ind_occ P) p.(pparams) && forallb (all_ind_occ P) p.(pindices)
      && all_ind_occ P p.(preturn)
      && all_ind_occ P c && forallb (fun b => all_ind_occ P b.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && all_ind_occ P c
  | tFix mfix _ => forallb (test_def (all_ind_occ P) (all_ind_occ P)) mfix
  | tCoFix mfix _ => forallb (test_def (all_ind_occ P) (all_ind_occ P)) mfix
  | tPrim p => test_prim (all_ind_occ P) p
  | tUp _ _ A => all_ind_occ P A
  | tUpA _ _ f => all_ind_occ P f
  end.

(** Occurrence of the variables [k..k+n-1] in the computational skeleton
    of a term: annotations are not inspected, as for [no_ind_occ], so the
    test is preserved by the translation to Template terms. *)
Fixpoint noccur_plain (k n : nat) (t : term) : bool :=
  match t with
  | tRel i => Nat.ltb i k || Nat.leb (k + n) i
  | tVar _ | tSort _ | tConst _ _ | tNat _ _ => true
  | tStr _ _ _ => true
  | tEvar ev args => forallb (noccur_plain k n) args
  | tProd _ _ _ A B => noccur_plain k n A && noccur_plain (S k) n B
  | tLambda _ _ _ A _ t => noccur_plain k n A && noccur_plain (S k) n t
  | tLetIn _ _ b B t _ =>
      noccur_plain k n b && noccur_plain k n B && noccur_plain (S k) n t
  | tApp _ _ _ _ _ u v => noccur_plain k n u && noccur_plain k n v
  | tInd _ _ args => forallb (noccur_plain k n) args
  | tConstruct _ _ _ args => forallb (noccur_plain k n) args
  | tCase ci p c brs =>
      (forallb (noccur_plain k n) p.(pparams)
       && noccur_plain (#|p.(pcontext)| + k) n p.(preturn))
      && noccur_plain k n c
      && forallb (fun b => noccur_plain (#|b.(bcontext)| + k) n b.(bbody)) brs
  | tProj _ _ _ _ c => noccur_plain k n c
  | tFix mfix _ => forallb (test_def (noccur_plain k n) (noccur_plain (#|mfix| + k) n)) mfix
  | tCoFix mfix _ => forallb (test_def (noccur_plain k n) (noccur_plain (#|mfix| + k) n)) mfix
  | tPrim p => test_prim (noccur_plain k n) p
  | tUp _ _ A => noccur_plain k n A
  | tUpA _ _ f => noccur_plain k n f
  end.

Module PCUICTerm <: Term.

  Definition term := term.
  Definition app_annot := app_annot.
  Definition mk_app_annot := @mk_app_annot term.
  Definition aa_arg := @aa_arg term.
  Definition map_annot_k := @map_annot_k term term.
  Definition test_annot_k := @test_annot_k term.
  Definition subst_instance_annot : UnivSubst app_annot := subst_instance_annot.

  Definition tRel := tRel.
  Definition tSort := tSort.
  Definition tUp := tUp.
  Definition tUpA := tUpA.
  Definition tProd := tProd.
  Definition tLambda := tLambda.
  Definition tLetIn := tLetIn.
  Definition tInd := tInd.
  Definition tConst := tConst.
  Definition tProj := tProj.
  Definition mkApps := mkApps.

  Definition lift := lift.
  Definition subst := subst.
  Definition closedn := closedn.
  Definition noccur_between := noccur_between.
  Definition no_ind_occ := no_ind_occ.
  Definition all_ind_occ := all_ind_occ.
  Definition noccur_plain := noccur_plain.
  Definition subst_instance_constr : UnivSubst term := subst_instance.
End PCUICTerm.

(* These functors derive the notion of local context and lift substitution, term lifting,
  the closed predicate to them. *)
Module PCUICEnvironment := Environment PCUICTerm.
Export PCUICEnvironment.
#[export] Remove Hints PCUICTerm.subst_instance_constr : typeclass_instances.
(* Do NOT `Include` this module, as this would sadly duplicate the rewrite database... *)


(** Decompose an arity into a context and a sort *)

Fixpoint destArity Γ (t : term) :=
  match t with
  | tProd na sA _ A B => destArity (Γ ,, vass na sA A) B
  | tLetIn na sB b B t _ => destArity (Γ ,, vdef na sB b B) t
  | tSort s => Some (Γ, s)
  | _ => None
  end.

(** The type of a constructor, with the universe instance applied.  There is no
    inductive substitution any more: a stored constructor type NAMES the
    inductives of its block, at the block's abstract instance, since a fully
    applied [tInd] carries its arguments and so cannot be produced by
    substituting a head into an application spine.  [subst_instance] alone
    turns the stored type into the type a use of the constructor has.

    This lives here rather than in PCUICTyping.v because
    PCUICCumulativitySpec.v is UPSTREAM of PCUICTyping.v and [conv_Construct]
    states its conclusion type with it.  The block and the constructor's
    position stay in the interface, although the body no longer reads them,
    because every rule and lemma that speaks of a constructor's type has them
    at hand. *)
Definition type_of_constructor (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (c : inductive * nat) (u : Instance.t) :=
  subst_instance u (cstr_type cdecl).

(** ** Well-formedness of a block's variance declaration

    Syntactic instance comparison can ignore a universe position declared
    [Variance.Irrelevant]. The check below restricts such levels to data
    determined by the parameters, as with Rocq's template levels.
    A level may occur in the TYPES of [ind_params] and [ind_indices], the
    conclusion sort and arity, and stored annotation sorts. It must be
    absent from the sort nodes and universe instances checked by [irr_free]
    in constructor arguments and result indices, projection types, and the
    BODIES of let bound parameters, which a constructor argument may
    mention (TO_REVIEW note 116.2). [cstr_type] and [cstr_arity] restate
    the parameters and are not inspected. *)
Section IrrelevantFree.
  Context (irr : nat -> bool).

  Definition irr_level (l : Level.t) :=
    match l with
    | Level.lvar n => irr n
    | _ => false
    end.

  Definition irr_free_universe (u : Universe.t) :=
    LevelExprSet.for_all (fun e => negb (irr_level (LevelExpr.get_level e))) u.

  Definition irr_free_sort (s : sort) :=
    match s with
    | sType u => irr_free_universe u
    | _ => true
    end.

  Definition irr_free_instance (u : Instance.t) := forallb irr_free_universe u.

  (** [own] recognises the recursive occurrences of the block being declared
      (its inductives at the block's own abstract instance), which may carry
      its levels.  The check reads exactly the data a Rocq term also has:
      sort nodes and universe instances, but neither the stored annotation
      sorts nor the stored annotation types ([tApp]'s domain and codomain,
      [tLambda]'s codomain, [tLetIn]'s body type), the motive sort of a
      [tCase], nor the instance and parameters of a [tProj]: these are
      checked bounds that duplicate data read elsewhere. *)
  Context (own : inductive -> Instance.t -> bool).

  Fixpoint irr_free (t : term) : bool :=
    match t with
    | tSort s => irr_free_sort s
    | tInd i u args => (own i u || irr_free_instance u) && forallb irr_free args
    | tConstruct _ _ u args => irr_free_instance u && forallb irr_free args
    | tConst _ u => irr_free_instance u
    | tEvar _ args => forallb irr_free args
    | tProd _ _ _ A B => irr_free A && irr_free B
    | tLambda _ _ _ A _ t => irr_free A && irr_free t
    | tApp _ _ _ _ _ f u => irr_free f && irr_free u
    | tLetIn _ _ b ty u _ => irr_free b && irr_free ty && irr_free u
    | tCase _ p c brs =>
        irr_free_instance p.(puinst) && forallb irr_free p.(pparams)
        && forallb irr_free p.(pindices) && irr_free p.(preturn) && irr_free c
        && forallb (fun br => irr_free br.(bbody)) brs
    | tProj _ _ _ _ c => irr_free c
    | tUp _ _ A => irr_free A
    | tUpA _ _ f => irr_free f
    | tFix mfix _ | tCoFix mfix _ =>
        forallb (fun d => irr_free d.(dtype) && irr_free d.(dbody)) mfix
    | tPrim p => test_primu irr_free_universe irr_free p
    | tStr n _ e => irr_free_instance n.(sn_list_univ) && irr_free e
    | _ => true
    end.

  Definition irr_free_decl (d : context_decl) :=
    irr_free d.(decl_type) && option_default irr_free d.(decl_body) true.

  Definition irr_free_context (Γ : context) := forallb irr_free_decl Γ.
End IrrelevantFree.

Definition irrelevant_positions (v : list Variance.t) (n : nat) : bool :=
  match nth_error v n with
  | Some Variance.Irrelevant => true
  | _ => false
  end.

(** No occurrence is a recursive one. *)
Definition no_own : inductive -> Instance.t -> bool := fun _ _ => false.

(** The recursive occurrences of the block [kn] with [ninds] bodies at
    instance [u], as Template's [abstract_inductive_block] recognises them. *)
Definition own_occurrence (kn : kername) (ninds : nat) (u : Instance.t) (i : inductive) (ui : Instance.t) : bool :=
  eqb i.(inductive_mind) kn && Nat.ltb i.(inductive_ind) ninds && eqb ui u.

(** The constructors' arguments and indices may mention the block itself at
    its own instance; the projection types are checked as they are.  The
    block's parameter and index TYPES, like its sort, may mention the
    irrelevant levels: a fully applied occurrence supplies the parameters and
    indices, whose own types then pin those levels, exactly as in Rocq's
    template polymorphism.  What must not mention them is the data an
    inhabitant stores or exposes.

    A constructor's telescope is the parameters followed by its arguments,
    so the bodies of let bound parameters are data its arguments read: with
    [Inductive I@{u} (A := Type@{u}) : Type@{u+1} := c : A -> I] the only
    argument type is a variable, yet [I@{0}] and [I@{1}] store different
    things (TO_REVIEW note 116.2).  They are checked once per constructor,
    so a block with no constructor, such as the arities stage of a
    declaration, is constrained by the shape of its variance list only. *)
Definition irr_free_let_bodies (irr : nat -> bool) (Γ : context) : bool :=
  forallb (fun d => option_default (irr_free irr no_own) d.(decl_body) true) Γ.

Definition irrelevant_variance_ok_body (irr : nat -> bool) (own : inductive -> Instance.t -> bool)
    (params : context) (idecl : one_inductive_body) :=
  forallb (fun c => irr_free_let_bodies irr params
                   && irr_free_context irr own c.(cstr_args)
                   && forallb (irr_free irr own) c.(cstr_indices)) idecl.(ind_ctors)
  && forallb (fun p => irr_free irr no_own p.(proj_type)) idecl.(ind_projs).

(** The well-formedness condition on the variance declaration of the block
    [kn]. *)
Definition irrelevant_variance_ok (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  match mdecl.(ind_variance) with
  | None => true
  | Some v =>
    forallb (irrelevant_variance_ok_body (irrelevant_positions v)
      (own_occurrence kn #|mdecl.(ind_bodies)|
        (Instance.of_level_instance (abstract_instance mdecl.(ind_universes))))
      mdecl.(ind_params))
      mdecl.(ind_bodies)
  end.

(** The variance list, when present, has one entry per level of a
    universe-polymorphic block. *)
Definition variance_universes_ok (mdecl : mutual_inductive_body) : bool :=
  match mdecl.(ind_variance), mdecl.(ind_universes) with
  | None, _ => true
  | Some v, Polymorphic_ctx (names, _) => #|v| =? #|names|
  | Some _, Monomorphic_ctx => false
  end.

(** The variance condition of [on_inductive] ([onVariance]). *)
Definition pcuic_inductive_variance_ok (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  variance_universes_ok mdecl && irrelevant_variance_ok kn mdecl.

Lemma irrelevant_variance_ok_arities_bodies irr own params l :
  forallb (fun b => irrelevant_variance_ok_body irr own params (arities_body b)) l = true.
Proof. by elim: l => //= b l ->. Qed.

(** A declaration's arities stage declares no variance. *)
Lemma pcuic_inductive_variance_ok_arities kn mdecl :
  pcuic_inductive_variance_ok kn (arities_decl mdecl) = true.
Proof. reflexivity. Qed.

Lemma pcuic_inductive_variance_ok_arities_decl kn mdecl :
  pcuic_inductive_variance_ok kn mdecl = true ->
  pcuic_inductive_variance_ok kn (arities_decl mdecl) = true.
Proof. intros _. reflexivity. Qed.

Module PCUICTermUtils <: TermUtils PCUICTerm PCUICEnvironment.

Definition destArity := destArity.
Definition inductive_variance_ok := pcuic_inductive_variance_ok.
Definition inductive_variance_ok_arities_decl := pcuic_inductive_variance_ok_arities_decl.

End PCUICTermUtils.


Ltac unf_term := unfold PCUICTerm.term in *; unfold PCUICTerm.tRel in *;
                 unfold PCUICTerm.tSort in *; unfold PCUICTerm.tProd in *;
                 unfold PCUICTerm.tLambda in *; unfold PCUICTerm.tLetIn in *;
                 unfold PCUICTerm.tInd in *; unfold PCUICTerm.tProj in *;
                 unfold PCUICTerm.lift in *; unfold PCUICTerm.subst in *;
                 unfold PCUICTerm.closedn in *; unfold PCUICTerm.noccur_between in *;
                 unfold PCUICTerm.subst_instance_constr in *;
                 unfold PCUICTermUtils.destArity in *.


Lemma context_assumptions_mapi_context f (ctx : context) :
  context_assumptions (mapi_context f ctx) = context_assumptions ctx.
Proof.
  now rw mapi_context_fold; len.
Qed.
#[global]
Hint Rewrite context_assumptions_mapi_context : len.

Module PCUICEnvTyping := EnvironmentTyping.EnvTyping PCUICTerm PCUICEnvironment PCUICTermUtils.
(** Included in PCUICTyping only *)

Module PCUICConversion := EnvironmentTyping.Conversion PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping.

Global Instance context_reflect`(ReflectEq term) :
  ReflectEq (list (BasicAst.context_decl sort term)) := _.

Local Ltac finish :=
  let h := fresh "h" in
  right ;
  match goal with
  | e : ?t <> ?u |- _ =>
    intro h ; apply e ; now inversion h
  end.

Local Ltac fcase c :=
  let e := fresh "e" in
  case c ; intro e ; [ subst ; try (left ; reflexivity) | finish ].

Definition string_of_predicate {term} (f : term -> string) (p : predicate term) :=
  "(" ^ "(" ^ String.concat "," (map f (pparams p)) ^ ")"
  ^ ",(" ^ String.concat "," (map f (pindices p)) ^ ")"
  ^ "," ^ string_of_universe_instance (puinst p)
  ^ ",(" ^ String.concat "," (map (string_of_name ∘ binder_name ∘ decl_name) (pcontext p)) ^ ")"
  ^ "," ^ f (preturn p) ^ ")".

(** An annotation is compared field by field.  Comparing only [aa_arg] would
    not be an equality test: two spines can agree on their arguments and
    disagree on the products they walk through. *)
Definition eqb_app_annot_gen {term} (eqsort : sort -> sort -> bool)
  (eqterm : term -> term -> bool) (a a' : app_annot_ term) :=
  eqb a.(aa_name) a'.(aa_name) &&
  eqsort a.(aa_sdom) a'.(aa_sdom) && eqsort a.(aa_scod) a'.(aa_scod) &&
  eqterm a.(aa_dom) a'.(aa_dom) && eqterm a.(aa_cod) a'.(aa_cod) &&
  eqterm a.(aa_arg) a'.(aa_arg).

Definition eqb_predicate_gen (eqb_univ_instance : Instance.t -> Instance.t -> bool)
  (eqsort : sort -> sort -> bool)
  (eqdecl : context_decl -> context_decl -> bool)
  (eqterm : term -> term -> bool) (p p' : predicate term) :=
  forallb2 eqterm p.(pparams) p'.(pparams) &&
  forallb2 eqterm p.(pindices) p'.(pindices) &&
  eqsort p.(psort) p'.(psort) &&
  eqb_univ_instance p.(puinst) p'.(puinst) &&
  forallb2 eqdecl p.(pcontext) p'.(pcontext) &&
  eqterm p.(preturn) p'.(preturn).

(** Syntactic syntactic equality *)

Definition eqb_predicate (eqterm : term -> term -> bool) (p p' : predicate term) :=
  eqb_predicate_gen eqb eqb (eqb_context_decl eqb eqterm) eqterm p p'.

(** Theory of [map] variants on branches and predicates. *)

(* The [map] rewrite database gathers all the map composition rewrite lemmas
  on these types. *)
#[global]
Hint Rewrite map_map_compose @compose_map_def length_map : map.

#[global]
Hint Rewrite @forallb_map : map.

Lemma map_predicate_map_predicate
      {term term' term''}
      (finst finst' : Instance.t -> Instance.t)
      (fs fs' : sort -> sort)
      (fa : term' -> term'')
      (fa' : term -> term')
      (g : term' -> term'')
      (g' : term -> term')
      (h : list (BasicAst.context_decl sort term') -> list (BasicAst.context_decl sort term''))
      (h' : list (BasicAst.context_decl sort term) -> list (BasicAst.context_decl sort term'))
      (p : predicate term) :
  map_predicate finst fs fa g h (map_predicate finst' fs' fa' g' h' p) =
  map_predicate (finst ∘ finst') (fs ∘ fs') (fa ∘ fa') (g ∘ g') (h ∘ h') p.
Proof.
  unfold map_predicate. destruct p; cbn.
  f_equal; apply map_map.
Qed.

Lemma map_predicate_id x :
  map_predicate (@id _) (@id sort) (@id term) (@id term) (@id _) x = id x.
Proof.
  unfold map_predicate; destruct x; cbn; unfold id.
  f_equal; apply map_id.
Qed.
#[global]
Hint Rewrite @map_predicate_id : map.

(** A property of the three terms an annotation carries.  The codomain lives
    under one binder, as in [test_annot_k]. *)
Definition on_annot {term} (P : term -> Type) (a : app_annot_ term) :=
  P a.(aa_dom) × P a.(aa_cod) × P a.(aa_arg).

Definition on_annot_k {term} (P : nat -> term -> Type) k (a : app_annot_ term) :=
  P k a.(aa_dom) × P (S k) a.(aa_cod) × P k a.(aa_arg).

Definition tCasePredProp_k
            (P : nat -> term -> Type)
            k (p : predicate term) :=
  All (P k) p.(pparams) × All (P k) p.(pindices) ×
  onctx_k P #|p.(pparams)| p.(pcontext) ×
  P (#|p.(pcontext)| + k) p.(preturn).

Definition tCasePredProp {term}
            (Pparams Preturn : term -> Type)
            (p : predicate term) :=
  All Pparams p.(pparams) ×
  All Pparams p.(pindices) ×
  onctx Pparams p.(pcontext) ×
  Preturn p.(preturn).

Lemma map_predicate_eq_spec {A B} (finst finst' : Instance.t -> Instance.t)
  (fs gs : sort -> sort) (fa ga : A -> B)
  (f' g' : A -> B) h h' (p : predicate A) :
  finst (puinst p) = finst' (puinst p) ->
  fs (psort p) = gs (psort p) ->
  map fa (pparams p) = map ga (pparams p) ->
  map fa (pindices p) = map ga (pindices p) ->
  h ≐1 h' ->
  f' (preturn p) = g' (preturn p) ->
  map_predicate finst fs fa f' h p = map_predicate finst' gs ga g' h' p.
Proof.
  intros. unfold map_predicate; f_equal; auto.
Qed.
#[global] Hint Resolve map_predicate_eq_spec : all.

Lemma map_predicate_k_eq_spec {A} (finst finst' : Instance.t -> Instance.t)
  (f g : nat -> A -> A) k k' (p : predicate A) :
  finst (puinst p) = finst' (puinst p) ->
  map (f k) (pparams p) = map (g k') (pparams p) ->
  map (f k) (pindices p) = map (g k') (pindices p) ->
  shiftf f k #|pcontext p| (preturn p) = shiftf g k' #|pcontext p| (preturn p) ->
  map_predicate_k finst f k p = map_predicate_k finst' g k' p.
Proof.
  intros. unfold map_predicate_k; f_equal; auto.
Qed.
#[global] Hint Resolve map_predicate_k_eq_spec : all.

Lemma map_decl_id_spec P f (d : context_decl) :
  ondecl P d ->
  (forall x : term, P x -> f x = x) ->
  map_decl f d = d.
Proof.
  intros Hc Hf.
  destruct Hc.
  unfold map_decl; destruct d; cbn in *. f_equal; eauto.
  destruct decl_body; simpl; eauto. f_equal.
  eauto.
Qed.

Lemma map_decl_id_spec_cond P p f (d : context_decl) :
  ondecl P d ->
  test_decl p d ->
  (forall x : term, P x -> p x -> f x = x) ->
  map_decl f d = d.
Proof.
  intros [].
  unfold map_decl; destruct d; cbn in *.
  unfold test_decl; simpl.
  intros [pty pbody]%andb_and. intros Hx.
  f_equal; eauto.
  destruct decl_body; simpl; eauto. f_equal.
  eauto.
Qed.

Lemma map_context_id_spec P f (ctx : context) :
  onctx P ctx ->
  (forall x : term, P x -> f x = x) ->
  map_context f ctx = ctx.
Proof.
  intros Hc Hf. induction Hc; simpl; auto.
  rw IHHc. f_equal; eapply map_decl_id_spec; eauto.
Qed.
#[global] Hint Resolve map_context_id_spec : all.

Lemma map_context_id_spec_cond P p f (ctx : context) :
  onctx P ctx ->
  test_context p ctx ->
  (forall x : term, P x -> p x -> f x = x) ->
  map_context f ctx = ctx.
Proof.
  intros Hc Hc' Hf. induction Hc in Hc' |- *; simpl; auto.
  revert Hc'; simpl; intros [hx hl]%andb_and.
  rw IHHc; auto. f_equal. eapply map_decl_id_spec_cond; eauto.
Qed.
#[global] Hint Resolve map_context_id_spec_cond : all.

Lemma map_predicate_id_spec {A} finst fs (fa : A -> A)
  (f' : A -> A) h (p : predicate A) :
  finst (puinst p) = puinst p ->
  fs (psort p) = psort p ->
  map fa (pparams p) = pparams p ->
  map fa (pindices p) = pindices p ->
  h (pcontext p) = pcontext p ->
  f' (preturn p) = preturn p ->
  map_predicate finst fs fa f' h p = p.
Proof.
  unfold map_predicate.
  intros -> -> -> -> -> ->; destruct p; auto.
Qed.
#[global] Hint Resolve map_predicate_id_spec : all.

Lemma map_predicate_k_id_spec {A} finst (f : nat -> A -> A) k (p : predicate A) :
  finst (puinst p) = puinst p ->
  map (f k) (pparams p) = pparams p ->
  map (f k) (pindices p) = pindices p ->
  shiftf f k #|p.(pcontext)| (preturn p) = preturn p ->
  map_predicate_k finst f k p = p.
Proof.
  unfold map_predicate_k, shiftf.
  intros -> -> -> ->; destruct p; auto.
Qed.
#[global] Hint Resolve map_predicate_k_id_spec : all.

#[global]
Instance map_predicate_proper {term} :
  Proper (`≐1` ==> `≐1` ==> `≐1` ==> Logic.eq ==> Logic.eq)%signature
    (@map_predicate term term id id).
Proof.
  intros eqf0 eqf1 eqf.
  intros eqf'0 eqf'1 eqf' h h' eqh'.
  intros x y ->.
  apply map_predicate_eq_spec; auto; now apply map_ext => x.
Qed.

#[global]
Instance map_predicate_proper' {term} f : Proper (`≐1` ==> `≐1` ==> Logic.eq ==> Logic.eq)
  (@map_predicate term term id id f).
Proof.
  intros eqf0 eqf1 eqf h h' eqh'.
  intros x y ->.
  apply map_predicate_eq_spec; auto.
Qed.

Lemma shiftf0 {A B} (f : nat -> A -> B) : shiftf f 0 ≐2 f.
Proof. intros x. unfold shiftf. now rw Nat.add_0_r. Qed.

#[global]
Hint Rewrite @shiftf0 : map.

Lemma map_predicate_k_map_predicate_k
  (finst finst' : Instance.t -> Instance.t)
  (f f' : nat -> term -> term)
  k k' (p : predicate term) :
  map_predicate_k finst f k (map_predicate_k finst' f' k' p) =
  map_predicate_k (finst ∘ finst') (fun i => f (i + k) ∘ f' (i + k')) 0 p.
Proof.
  unfold map_predicate, map_predicate_k. destruct p; cbn.
  f_equal; try (now rw map_map); now len.
Qed.
#[global]
Hint Rewrite map_predicate_k_map_predicate_k : map.

Lemma map_predicate_map_predicate_k
  (finst finst' : Instance.t -> Instance.t)
  (f : term -> term) (f' : nat -> term -> term)
  k (p : predicate term) :
  map_predicate finst id f f id
    (map_predicate_k finst' f' k p) =
  map_predicate_k (finst ∘ finst') (fun k => f ∘ f' k) k p.
Proof.
  unfold map_predicate, map_predicate_k. destruct p; cbn.
  f_equal; now rw map_map.
Qed.
#[global]
Hint Rewrite map_predicate_map_predicate_k : map.

Lemma map_predicate_k_map_predicate
  (finst finst' : Instance.t -> Instance.t)
  (f' : term -> term) (f : nat -> term -> term)
  k (p : predicate term) :
  map_predicate_k finst f k
    (map_predicate finst' id f' f' id p) =
  map_predicate_k (finst ∘ finst') (fun k => (f k) ∘ f') k p.
Proof.
  unfold map_predicate, map_predicate_k. destruct p; cbn.
  f_equal; len; auto; now rw map_map.
Qed.
#[global]
Hint Rewrite map_predicate_k_map_predicate : map.

Lemma map_branch_map_branch
      {term term' term''}
      (f : term' -> term'')
      (f' : term -> term')
      h h'
      (b : branch term) :
  map_branch f h (map_branch f' h' b) =
  map_branch (f ∘ f') (h ∘ h') b.
Proof.
  unfold map_branch; destruct b; cbn.
  f_equal.
Qed.
#[global]
Hint Rewrite @map_branch_map_branch : map.

Lemma map_branch_k_map_branch_k_id (f f' : nat -> term -> term) k k' (b : branch term) :
  map_branch_k f id k (map_branch_k f' id k' b) =
  map_branch_k (fun i => f (i + k) ∘ f' (i + k')) id 0 b.
Proof.
  unfold map_branch, map_branch_k; destruct b; cbn. len.
  f_equal.
Qed.
#[global]
Hint Rewrite map_branch_k_map_branch_k_id : map.

Lemma map_branch_map_branch_k
      (f : term -> term)
      (f' : nat -> term -> term) k
      (b : branch term) :
  map_branch f id (map_branch_k f' id k b) =
  map_branch_k (fun k => f ∘ (f' k)) id k b.
Proof.
  unfold map_branch, map_branch_k; destruct b; cbn.
  f_equal.
Qed.

#[global]
Hint Rewrite map_branch_map_branch_k : map.
Lemma map_branch_k_map_branch
      (f' : term -> term)
      (f : nat -> term -> term) k
      (b : branch term) :
  map_branch_k f id k (map_branch f' id b) =
  map_branch_k (fun k => f k ∘ f') id k b.
Proof.
  unfold map_branch, map_branch_k; destruct b; cbn. len.
  f_equal.
Qed.

#[global]
Hint Rewrite map_branch_k_map_branch : map.

Lemma map_branch_id x : map_branch (@id term) id x = id x.
Proof.
  unfold map_branch, id; destruct x; cbn.
  f_equal.
Qed.
#[global]
Hint Rewrite @map_branch_id : map.

Lemma map_decl_eq_spec {S A B} {P : A -> Type} {d : BasicAst.context_decl S A} {f g : A -> B} :
  ondecl P d ->
  (forall x, P x -> f x = g x) ->
  map_decl f d = map_decl g d.
Proof.
  destruct d; cbn; intros [Pty Pbod] Hfg.
  unfold map_decl; cbn in *; f_equal.
  * destruct decl_body; cbn in *; eauto. f_equal.
    eauto.
  * eauto.
Qed.

Lemma map_context_eq_spec {S A B} P (f g : A -> B) (ctx : list (BasicAst.context_decl S A)) :
  onctx P ctx ->
  (forall x, P x -> f x = g x) ->
  map_context f ctx = map_context g ctx.
Proof.
  intros onc Hfg.
  induction onc; simpl; auto.
  rw IHonc. f_equal.
  eapply map_decl_eq_spec; eauto.
Qed.

Lemma map_branch_eq_spec {A B} (f g : A -> B) h h' (x : branch A) :
  f (bbody x) = g (bbody x) ->
  h ≐1 h' ->
  map_branch f h x = map_branch g h' x.
Proof.
  intros. unfold map_branch; f_equal; auto.
Qed.
#[global] Hint Resolve map_branch_eq_spec : all.

Lemma map_branch_k_eq_spec {A B} (f g : nat -> A -> B) h h' k k' (x : branch A) :
  shiftf f k #|x.(bcontext)| (bbody x) = shiftf g k' #|x.(bcontext)| (bbody x) ->
  h ≐1 h' ->
  map_branch_k f h k x = map_branch_k g h' k' x.
Proof.
  intros. unfold map_branch_k; f_equal; auto.
Qed.
#[global] Hint Resolve map_branch_eq_spec : all.

#[global]
Instance map_branch_proper {term} : Proper (`≐1` ==> `≐1` ==> Logic.eq ==> Logic.eq)
  (@map_branch term term).
Proof.
  intros eqf0 eqf1 eqf h h' eqh'.
  intros x y ->.
  apply map_branch_eq_spec; auto.
Qed.

Lemma id_id {A} : @id A ≐1 id.
Proof. now intros x. Qed.
#[global] Hint Resolve id_id : core.

Lemma map_branch_id_spec (f : term -> term) (x : branch term) :
  f (bbody x) = (bbody x) ->
  map_branch f id x = x.
Proof.
  intros. rw (map_branch_eq_spec _ id id id); auto.
  now rw map_branch_id.
Qed.
#[global] Hint Resolve map_branch_id_spec : all.

Lemma map_branch_k_id_spec (f : nat -> term -> term) h k (x : branch term) :
  h (bcontext x) = bcontext x ->
  shiftf f k #|x.(bcontext)| (bbody x) = (bbody x) ->
  map_branch_k f h k x = x.
Proof.
  intros. unfold map_branch_k.
  destruct x; simpl in *; f_equal; eauto.
Qed.
#[global] Hint Resolve map_branch_k_id_spec : all.

Lemma map_branches_map_branches
      {term term' term''}
      (f : term' -> term'')
      (f' : term -> term')
      h h'
      (l : list (branch term)) :
  map (fun b => map_branch f h (map_branch f' h' b)) l =
  map (map_branch (f ∘ f') (h ∘ h')) l.
Proof.
  eapply map_ext => b. apply map_branch_map_branch.
Qed.

Lemma mapu_prim_compose {term term' term''}
  f (g : term' -> term'') f' (g' : term -> term') : mapu_prim f g ∘ mapu_prim f' g' ≐1 mapu_prim (f ∘ f') (g ∘ g').
Proof.
  intros [? []]; cbn => //. do 3 f_equal.
  unfold mapu_array_model; destruct a => //=. now rw map_map_compose.
Qed.

Lemma mapu_prim_compose_rew {term term' term''}
  f (g : term' -> term'') f' (g' : term -> term') :
  forall x, mapu_prim f g (mapu_prim f' g' x) = mapu_prim (f ∘ f') (g ∘ g') x.
Proof. intros x. now rw (mapu_prim_compose _ _ _ _ x). Qed.

#[global] Hint Rewrite @mapu_prim_compose_rew : map.

Lemma prim_val_tag_map {term term'} (p : PCUICPrimitive.prim_val term) fu (ft : term -> term') :
  prim_val_tag (mapu_prim fu ft p) = prim_val_tag p.
Proof.
  destruct p as [? []] => //.
Qed.

Lemma mapu_array_model_proper_cond {term term'} (P : term -> Type) (l l' : Universe.t -> Universe.t) (f g : term -> term') a :
  l ≐1 l' -> (forall x, P x -> f x = g x) ->
  P a.(array_type) × P a.(array_default) × All P a.(array_value) ->
  mapu_array_model l f a = mapu_array_model l' g a.
Proof.
  destruct a; cbn ; rw /mapu_array_model /=. intros hl hf [? []]; f_equal; eauto.
  induction a; cbn => //. rw IHa. rw hf //.
Qed.

Lemma primProp_map_eq {term term'} P p l l' (f g : term -> term') :
  tPrimProp P p ->
  l ≐1 l' ->
  (forall x, P x -> f x = g x) ->
  mapu_prim l f p = mapu_prim l' g p.
Proof.
  destruct p as [? []]; cbn => //.
  intros [? []] hl hp. do 2 f_equal.
  eapply mapu_array_model_proper_cond; tea. intuition auto.
Qed.

Lemma primProp_map_id {term} P p (f : term -> term) :
  tPrimProp P p ->
  (forall x, P x -> f x = x) ->
  map_prim f p = p.
Proof.
  intros hp hf.
  rw (primProp_map_eq P p id id f id) //.
  destruct p as [? []]; cbn => //.
  destruct a => //=. rw /mapu_array_model /=. rw map_id //.
Qed.

Lemma test_prim_primProp {term} {P p} : @test_prim term P p -> tPrimProp P p.
Proof.
  destruct p as [? []]; cbn => //.
  move/andP => [] /andP[]. intuition auto.
  now eapply forallb_All in a0.
Qed.

Lemma primProp_test_prim {P : term -> bool} {p} : tPrimProp P p -> test_prim P p.
Proof.
  destruct p as [? []]; cbn => //. intros. rtoProp.
  intuition auto.
  now eapply All_forallb.
Qed.

Lemma tPrimProp_impl {term} {P Q : term -> Type} {p} : tPrimProp P p -> (forall x, P x -> Q x) -> tPrimProp Q p.
Proof.
  intros hp hpq; destruct p as [? []]; cbn in * => //. intuition auto.
  eapply All_impl; tea.
Qed.

Lemma tPrimProp_prod {term} {P Q : term -> Type} {p} : tPrimProp P p -> tPrimProp Q p -> tPrimProp (fun x => P x × Q x) p.
Proof.
  destruct p as [? []]; cbn => //. intuition auto.
  now eapply All_prod.
Qed.

Lemma primProp_map {term} (P : term -> Type) f (p : PCUICPrimitive.prim_val term) :
  tPrimProp (fun x => P (f x)) p ->
  tPrimProp P (map_prim f p).
Proof.
  destruct p as [? []]; cbn => //. intuition eauto. now eapply All_map.
Qed.

Lemma primProp_map_inv {term} (P : term -> Type) f (p : PCUICPrimitive.prim_val term) :
  tPrimProp P (map_prim f p) ->
  tPrimProp (fun x => P (f x)) p.
Proof.
  destruct p as [? []]; cbn => //. intuition eauto; now eapply All_map_inv.
Qed.

Lemma primProp_mapu_id {P : term -> Type} {pu put} p f g :
  tPrimProp P p -> test_primu pu put p ->
  (forall u, pu u -> f u = u) ->
  (forall t, P t -> put t -> g t = t) ->
  mapu_prim f g p = p.
Proof.
  intros hp ht hf hg.
  destruct p as [? []]; cbn => //. f_equal. f_equal.
  destruct a; destruct hp; cbn in *. unfold mapu_array_model; cbn.
  rtoProp. destruct p0. f_equal; intuition eauto.
  eapply forallb_All in H2. eapply All_prod in a; tea.
  All_map. eapply All_impl; tea. intuition eauto. apply hg; intuition auto.
Qed.

Lemma test_primu_test_primu_tPrimProp {P : term -> Type} {pu put} {pu' : Universe.t -> bool} {put' : term -> bool} p f g :
  tPrimProp P p -> test_primu pu put p ->
  (forall u, pu u -> pu' (f u)) ->
  (forall t, P t -> put t -> put' (g t)) ->
  test_primu pu' put' (mapu_prim f g p).
Proof.
  intros hp ht hf hg.
  destruct p as [? []]; cbn => //.
  destruct a; destruct hp; cbn in *.
  rtoProp. destruct p0. intuition eauto.
  eapply forallb_All in H2. eapply All_prod in a; tea.
  eapply All_forallb, All_map, All_impl; tea. intuition eauto. apply hg; intuition auto.
Qed.

Lemma test_prim_mapu {term term'} {put : term' -> bool} {l} {f : term -> term'} {p} :
  test_prim put (mapu_prim l f p) = test_prim (fun x => put (f x)) p.
Proof.
  destruct p as [? []]; cbn; eauto.
  now rw forallb_map.
Qed.
#[global] Hint Rewrite @test_prim_mapu : map.

Lemma test_prim_eq_spec {P : term -> Type} {put} {put' : term -> bool} p :
  tPrimProp P p ->
  (forall t, P t -> put t = put' t) ->
  test_prim put p = test_prim put' p.
Proof.
  destruct p as [? []]; cbn => //. intuition eauto.
  f_equal; eauto. f_equal; eauto.
  eapply All_forallb_eq_forallb; tea.
Qed.

Definition tCaseBrsProp {A} (P : A -> Type) (l : list (branch A)) :=
  All (fun x => onctx P (bcontext x) × P (bbody x)) l.

Definition tCaseBrsProp_k (P : nat -> term -> Type) (p : predicate term) k (l : list (branch term)) :=
  All (fun x => onctx_k P (#|p.(pparams)|) (bcontext x) × P (#|x.(bcontext)| + k) (bbody x)) l.

Lemma case_brs_map_spec {A B} {P : A -> Type} {l} {f g : A -> B}
  {h h' : list (BasicAst.context_decl sort A) -> list (BasicAst.context_decl sort B)} :
  tCaseBrsProp P l -> (forall x, P x -> f x = g x) -> h ≐1 h' ->
  map_branches f h l = map_branches g h' l.
Proof.
  intros. red in X.
  eapply All_map_eq; [|exact (fun _ proof => proof)]. eapply All_impl; eauto. simpl; intros.
  destruct X0.
  apply map_branch_eq_spec; eauto.
Qed.

Lemma map_decl_eqP_spec {S A B} {P : A -> Type} {p : A -> bool}
   {d : BasicAst.context_decl S A} {f g : A -> B} :
  ondecl P d ->
  test_decl p d ->
  (forall x, P x -> p x -> f x = g x) ->
  map_decl f d = map_decl g d.
Proof.
  destruct d; cbn; intros [Pty Pbod] [pty pbody]%andb_and Hfg.
  unfold map_decl; cbn in *; f_equal.
  * destruct decl_body; cbn in *; eauto. f_equal.
    eauto.
  * eauto.
Qed.

Lemma map_context_eqP_spec {S A B} {P : A -> Type} {p : A -> bool}
   {ctx : list (BasicAst.context_decl S A)} {f g : A -> B} :
  All (ondecl P) ctx ->
  test_context p ctx ->
  (forall x, P x -> p x -> f x = g x) ->
  map_context f ctx = map_context g ctx.
Proof.
  intros Ha Hctx Hfg. induction Ha; simpl; auto.
  revert Hctx; simpl; intros [Hx Hl]%andb_and.
  rw IHHa; f_equal; auto.
  eapply map_decl_eqP_spec; eauto.
Qed.

Lemma mapi_context_eqP_spec {S A B} {P : A -> Type} {ctx : list (BasicAst.context_decl S A)} {f g : nat -> A -> B} :
  All (ondecl P) ctx ->
  (forall k x, P x -> f k x = g k x) ->
  mapi_context f ctx = mapi_context g ctx.
Proof.
  intros Ha Hfg. induction Ha; simpl; auto.
  rw IHHa; f_equal.
  destruct p as [Hty Hbody].
  unfold map_decl; destruct x ; cbn in *; f_equal.
  * destruct decl_body; cbn in *; auto.
    f_equal. eauto.
  * eauto.
Qed.

Lemma mapi_context_eqP_id_spec {S A} {P : A -> Type} {ctx : list (BasicAst.context_decl S A)} {f : nat -> A -> A} :
  All (ondecl P) ctx ->
  (forall k x, P x -> f k x = x) ->
  mapi_context f ctx = ctx.
Proof.
  intros Ha Hfg. induction Ha; simpl; auto.
  rw IHHa; f_equal.
  destruct p as [Hty Hbody].
  unfold map_decl; destruct x ; cbn in *; f_equal.
  * destruct decl_body; cbn in *; auto.
    f_equal. eauto.
  * eauto.
Qed.

Lemma mapi_context_eqP_test_id_spec {S A} {P : A -> Type} (p : nat -> A -> bool)
  k {ctx : list (BasicAst.context_decl S A)} {f : nat -> A -> A} :
  All (ondecl P) ctx ->
  test_context_k p k ctx ->
  (forall k (x : A), P x -> p k x -> f k x = x) ->
  mapi_context (shiftf f k) ctx = ctx.
Proof.
  intros Ha ht Hfg. revert ht.
  induction Ha; simpl; auto.
  intros [hl [hty hbod]%andb_and]%andb_and.
  rw IHHa; auto; f_equal.
  destruct p0 as [Hty Hbody].
  unfold map_decl; destruct x ; cbn in *; f_equal; eauto.
  destruct decl_body; cbn in *; auto.
  f_equal. unfold shiftf. eapply Hfg; auto.
Qed.

Lemma test_context_k_eqP_id_spec {S A} {P : A -> Type} (p q : nat -> A -> bool) k k' {ctx : list (BasicAst.context_decl S A)} :
  All (ondecl P) ctx ->
  test_context_k p k ctx ->
  (forall i (x : A), P x -> p (i + k) x -> q (i + k') x) ->
  test_context_k q k' ctx.
Proof.
  intros Ha ht Hfg. revert ht.
  induction Ha; simpl; auto.
  intros [hl [hty hbod]%andb_and]%andb_and.
  rw IHHa; simpl; auto.
  destruct p0 as [Hty Hbody].
  unfold test_decl; destruct x ; cbn in *; eauto.
  destruct decl_body; cbn in *; auto.
  rw !Hfg; auto.
Qed.

Lemma test_context_k_eqP_eq_spec {S A} {P : A -> Type} (p q : nat -> A -> bool) k k' {ctx : list (BasicAst.context_decl S A)} :
  All (ondecl P) ctx ->
  (forall i (x : A), P x -> p (i + k) x = q (i + k') x) ->
  test_context_k p k ctx = test_context_k q k' ctx.
Proof.
  intros Ha Hfg.
  induction Ha; simpl; auto.
  rw IHHa; auto; f_equal.
  destruct p0 as [Hty Hbody].
  unfold test_decl; destruct x ; cbn in *; f_equal; eauto.
  destruct decl_body; cbn in *; auto;
  rw !Hfg; auto.
Qed.

Lemma test_context_k_eq_spec (p q : nat -> term -> bool) k k' {ctx : context} :
  (p ≐2 q) ->
  k = k' ->
  test_context_k p k ctx = test_context_k q k' ctx.
Proof.
  intros Hfg <-.
  induction ctx as [|[na [b|] ty ?] ctx]; simpl; auto; now rw IHctx Hfg.
Qed.

Lemma test_context_k_eq (p : nat -> term -> bool) n (ctx : context) :
  test_context_k p n ctx = alli (fun k d => test_decl (p (n + k)) d) 0 (List.rev ctx).
Proof.
  induction ctx; simpl; auto.
  rw IHctx alli_app /= andb_comm andb_true_r andb_comm. f_equal.
  len. now rw Nat.add_comm.
Qed.

#[global]
Instance test_context_k_Proper : Proper (`≐2` ==> Logic.eq ==> `≐1`) (@test_context_k sort term).
Proof.
  intros f g Hfg k k' <- ctx.
  now apply test_context_k_eq_spec.
Qed.

#[global]
Instance test_predicate_k_Proper : Proper (`≐1` ==> `≐2` ==> Logic.eq ==> `≐1`) (@test_predicate_k term).
Proof.
  intros hi hi' eqhi f g Hfg k k' <- ctx.
  unfold test_predicate_k. rw eqhi.
  now setoid_rewrite Hfg.
Qed.

#[global]
Instance test_predicate_ku_Proper :
  Proper (`≐2` ==> `≐2` ==> `≐2` ==> Logic.eq ==> `≐1`) (@test_predicate_ku term).
Proof.
  intros hi hi' eqhi hs hs' eqhs f g Hfg k k' <- ctx.
  unfold test_predicate_ku. rw eqhi.
  setoid_rewrite eqhs. now setoid_rewrite Hfg.
Qed.

#[global]
Instance test_branch_k_Proper p : Proper (`≐2` ==> Logic.eq ==> `≐1`) (@test_branch_k term p).
Proof.
  intros f g Hfg k k' <- ctx.
  unfold test_branch_k.
  now setoid_rewrite Hfg.
Qed.

Lemma case_brs_map_spec_cond {A B} {P : A -> Type} pctx p {l} {f g : A -> B} {h h'}:
  tCaseBrsProp P l ->
  forallb (test_branch pctx p) l ->
  (forall x, P x -> p x -> f x = g x) ->
  (* (forall ctx, onctx P ctx -> test_context pctx ctx -> h ctx = h' ctx) -> *)
  h ≐1 h' ->
  map_branches f h l = map_branches g h' l.
Proof.
  intros. red in X.
  eapply forallb_All in H.
  eapply All_map_eq; [|exact (fun _ proof => proof)].
  eapply All_prod in X; tea. clear H.
  eapply All_impl; eauto. simpl; intros br [[]%andb_and []].
  apply map_branch_eq_spec; eauto.
  (*eapply map_context_eqP_spec; eauto.*)
Qed.

Lemma case_brs_map_k_spec {A B} {P : A -> Type} {k l} {f g : nat -> A -> B} {h h'} :
  tCaseBrsProp P l ->
  (forall k x, P x -> f k x = g k x) ->
  h ≐1 h' ->
  map_branches_k f h k l = map_branches_k g h' k l.
Proof.
  intros. red in X.
  eapply All_map_eq; [|exact (fun _ proof => proof)]. eapply All_impl; eauto. simpl; intros.
  apply map_branch_k_eq_spec; eauto.
  unfold shiftf. now apply H.
Qed.

Lemma case_brs_forallb_map_spec {A B} {P : A -> Type} {pctx p : A -> bool}
      {l} {f g : A -> B} {h h'} :
  tCaseBrsProp P l ->
  forallb (test_branch pctx p) l ->
  (forall x, P x -> p x -> f x = g x) ->
  h ≐1 h' ->
  map (map_branch f h) l = map (map_branch g h') l.
Proof.
  intros.
  eapply All_map_eq; [|exact (fun _ proof => proof)]. red in X. apply forallb_All in H.
  eapply All_impl. eapply All_prod. exact X. exact H. simpl.
  intros [bctx bbod] [Hbr hb]. cbn in *.
  unfold map_branch; cbn. f_equal.
  - apply H1.
  - eapply H0; eauto. apply Hbr.
    now move/andb_and: hb => [].
Qed.

Lemma test_context_map (p : term -> bool) f (ctx : context) :
  test_context p (map_context f ctx) = test_context (p ∘ f) ctx.
Proof.
  induction ctx; simpl; auto.
  rw IHctx. f_equal.
  now rw test_decl_map_decl.
Qed.
#[global]
Hint Rewrite test_context_map : map.

Lemma test_context_app (p : term -> bool) (Γ Δ : context) :
  test_context p (Γ ,,, Δ) = test_context p Γ && test_context p Δ.
Proof using Type.
  induction Δ; simpl; auto.
  - now rw andb_true_r.
  - now rw IHΔ andb_assoc.
Qed.

Lemma onctx_test P (p q : term -> bool) (ctx : context) :
  onctx P ctx ->
  test_context p ctx ->
  (forall t, P t -> p t -> q t) ->
  test_context q ctx.
Proof.
  intros Hc tc HP. revert tc.
  induction Hc; simpl; auto.
  destruct p0.
  intros [pl [pbod pty]%andb_and]%andb_and.
  rw (IHHc pl); simpl.
  unfold test_decl.
  rw (HP _ p0 pty) andb_true_r; simpl.
  destruct (decl_body x); simpl in *; eauto.
Qed.

Module PCUICLookup := EnvironmentTyping.Lookup PCUICTerm PCUICEnvironment.
Include PCUICLookup.

Derive NoConfusion for global_decl.

Module PCUICGlobalMaps := EnvironmentTyping.GlobalMaps
  PCUICTerm
  PCUICEnvironment
  PCUICTermUtils
  PCUICEnvTyping
  PCUICConversion
  PCUICLookup
.
Include PCUICGlobalMaps.

(** ** Entries

  The kernel accepts these inputs and typechecks them to produce
  declarations. Reflects [kernel/entries.mli].
*)

(** *** Constant and axiom entries *)

Record parameter_entry := {
  parameter_entry_type      : term;
  parameter_entry_universes : universes_decl }.

Record definition_entry := {
  definition_entry_type      : term;
  definition_entry_body      : term;
  definition_entry_universes : universes_decl;
  definition_entry_opaque    : bool }.

Inductive constant_entry :=
| ParameterEntry  (p : parameter_entry)
| DefinitionEntry (def : definition_entry).

Derive NoConfusion for parameter_entry definition_entry constant_entry.

(** *** Inductive entries *)

(** Mutual inductive bodies follow the kernel entry representation. *)

Inductive local_entry :=
| LocalDef : term -> local_entry (* local let binding *)
| LocalAssum : term -> local_entry.

Record one_inductive_entry := {
  mind_entry_typename : ident;
  mind_entry_arity : term;
  mind_entry_template : bool; (* template polymorphism *)
  mind_entry_consnames : list ident;
  mind_entry_lc : list term (* constructor list *) }.

Record mutual_inductive_entry := {
  mind_entry_record    : option (option ident);
  (* Is this mutual inductive defined as a record?
     If so, is it primitive, using binder name [ident]
     for the record in primitive projections ? *)
  mind_entry_finite    : recursivity_kind;
  mind_entry_params    : context;
  mind_entry_inds      : list one_inductive_entry;
  mind_entry_universes : universes_decl;
  mind_entry_private   : option bool
  (* Private flag for sealing an inductive definition in an enclosing
     module. Not handled by.Common Rocq yet. *) }.

Derive NoConfusion for local_entry one_inductive_entry mutual_inductive_entry.
