(* Distributed under the terms of the MIT license. *)
(** * Lean imports: Template helpers and the quotient interface

    The first part of the port of the old OCaml importer
    ([tools/lean-template-import]) to Rocq:

    - the outcome type [ires] of every step of the translation: a value,
      a rejection (the input is wrong: exit code 1) or a refusal (the
      input is not supported or malformed: exit code 2), standing for
      the exceptions [Lean_export.Rejected] and [Lean_export.Error] (and
      [Failure], [Invalid_argument] and [Not_found], which the old
      [main.ml] also reported as declined);
    - Lean names, resolved to their components ([lean_name]), the name
      scheme of the generated declarations ([kn], [kn_rec] for
      recursors) and the helpers of
      [template_util.ml];
    - [quotient_template.ml]: the predeclared quotient interface of
      rocq-lean-import's [Lean.v], as Template syntax.

    Nothing here is verified: acceptance is decided by the environment
    checker alone.  [LeanTranslate] is the rest of the port. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson.
Import ListNotations.
Local Open Scope bs_scope.

(** ** Outcomes *)

Inductive ires (A : Type) : Type :=
| IOk (a : A)
| IReject (msg : string)
| IDecline (msg : string).
Arguments IOk {A} a.
Arguments IReject {A} msg.
Arguments IDecline {A} msg.

Definition ibind {A B} (m : ires A) (k : A -> ires B) : ires B :=
  match m with
  | IOk a => k a
  | IReject msg => IReject msg
  | IDecline msg => IDecline msg
  end.

Declare Scope ires_scope.
Notation "'ilet' x ':=' m 'in' k" := (ibind m (fun x => k))
  (at level 100, x pattern, m at level 200, k at level 200, right associativity) : ires_scope.
Local Open Scope ires_scope.

(** [List.map] with a failing function, left to right as OCaml's
    [List.map]: the first failure is the outcome. *)
Fixpoint imap {A B} (f : A -> ires B) (l : list A) : ires (list B) :=
  match l with
  | [] => IOk []
  | x :: l => ilet y := f x in ilet ys := imap f l in IOk (y :: ys)
  end.

(** ** Lean names *)

(** A Lean name, root first: [Nat.succ] is [[NStr "Nat"; NStr "succ"]], the
    anonymous name is [[]]. *)
Inductive lean_comp : Set := NStr (s : string) | NNum (n : N).
Definition lean_name := list lean_comp.

Definition comp_eqb (a b : lean_comp) : bool :=
  match a, b with
  | NStr s, NStr t => String.eqb s t
  | NNum n, NNum m => N.eqb n m
  | _, _ => false
  end.

Fixpoint name_eqb (a b : lean_name) : bool :=
  match a, b with
  | [], [] => true
  | x :: a, y :: b => comp_eqb x y && name_eqb a b
  | _, _ => false
  end.

Definition string_of_N (n : N) : string := print_N n "".

(** [Lean_export.show]: the components joined by dots. *)
Definition show_name (n : lean_name) : string :=
  String.concat "." (map (fun c => match c with NStr s => s | NNum n => string_of_N n end) n).

(** yojson's escaping ([Yojson.Safe.to_string]). *)
Definition hex_digit (n : nat) : Byte.byte :=
  match Byte.of_nat (if Nat.ltb n 10 then n + 48 else n + 87) with Some b => b | None => "0"%byte end.

Fixpoint yojson_escape (s : string) : string :=
  match s with
  | String.EmptyString => String.EmptyString
  | String.String b s =>
    let rest := yojson_escape s in
    let n := Byte.to_nat b in
    if Nat.eqb n 34 then "\""" ^ rest
    else if Nat.eqb n 92 then "\\" ^ rest
    else if Nat.eqb n 8 then "\b" ^ rest
    else if Nat.eqb n 12 then "\f" ^ rest
    else if Nat.eqb n 10 then "\n" ^ rest
    else if Nat.eqb n 13 then "\r" ^ rest
    else if Nat.eqb n 9 then "\t" ^ rest
    else if Nat.ltb n 32 || Nat.eqb n 127 then
      "\u00" ^ String.String (hex_digit (Nat.div n 16)) (String.String (hex_digit (Nat.modulo n 16)) rest)
    else String.String b rest
  end.

(** [Yojson.Safe.to_string (Lean_export.name_json n)]: a JSON array of
    strings and integers, compact. *)
Definition render_name (n : lean_name) : string :=
  "[" ^ String.concat "," (map (fun c => match c with
    | NStr s => """" ^ yojson_escape s ^ """"
    | NNum n => string_of_N n end) n) ^ "]".

(** ** Template helpers ([template_util.ml]) *)

(** The kernel name of the specialization of [name] at the sort mask
    [mask] (bit [i] set when the [i]-th universe parameter is [SProp]). *)
Definition kn (name : lean_name) (mask : N) : kername :=
  (MPfile ["LeanDirect"], render_name name ^ "@" ^ string_of_N mask).

(** The same for a recursor, in the module [LeanDirect.Rec], so that a
    recursor can be told from a definition by its name alone. *)
Definition kn_rec (name : lean_name) (mask : N) : kername :=
  (MPdot (MPfile ["LeanDirect"]) "Rec", render_name name ^ "@" ^ string_of_N mask).

Definition ind (k : kername) : inductive := {| inductive_mind := k; inductive_ind := 0 |}.

Definition binder (n : lean_name) : aname :=
  {| binder_name := match n with [] => nAnon | _ => nNamed (show_name n) end;
     binder_relevance := Relevant |}.

Definition with_relevance (n : aname) (r : relevance) : aname :=
  {| binder_name := binder_name n; binder_relevance := r |}.

Definition rel (n : nat) : term := tRel n.
Definition lift0 (n : nat) (t : term) : term := lift n 0 t.
Definition subst0 (xs : list term) (t : term) : term := subst xs 0 t.
Definition inst (u : Instance.t) (t : term) : term := subst_instance_constr u t.
Definition app : term -> list term -> term := mkApps.

Fixpoint deapp (t : term) : term * list term :=
  match t with
  | tApp f xs => let '(f, ys) := deapp f in (f, (ys ++ xs)%list)
  | t => (t, [])
  end.

(** The outermost products, outermost first. *)
Fixpoint products (t : term) : Env.context * term :=
  match t with
  | tProd n a b => let '(ds, c) := products b in (Env.vass n a :: ds, c)
  | t => ([], t)
  end.

Definition prods (ds : Env.context) (t : term) : term :=
  fold_right (fun d t => tProd (decl_name d) (decl_type d) t) t ds.
Definition lambdas (ds : Env.context) (t : term) : term :=
  fold_right (fun d t => tLambda (decl_name d) (decl_type d) t) t ds.

Fixpoint take {A} (n : nat) (xs : list A) : ires (list A) :=
  match n, xs with
  | 0, _ => IOk []
  | S n, x :: xs => ilet ys := take n xs in IOk (x :: ys)
  | S _, [] => IDecline "too few binders/arguments"
  end.

Fixpoint drop {A} (n : nat) (xs : list A) : ires (list A) :=
  match n, xs with
  | 0, xs => IOk xs
  | S n, _ :: xs => drop n xs
  | S _, [] => IDecline "too few binders/arguments"
  end.

(** [List.nth] and [List.hd], failing as OCaml's. *)
Fixpoint nth_i {A} (xs : list A) (n : nat) : ires A :=
  match xs, n with
  | x :: _, 0 => IOk x
  | _ :: xs, S n => nth_i xs n
  | [], _ => IDecline "nth"
  end.

Definition hd_i {A} (xs : list A) : ires A :=
  match xs with x :: _ => IOk x | [] => IDecline "hd" end.

(** [List.init]. *)
Definition list_init {A} (n : nat) (f : nat -> A) : list A := map f (seq 0 n).

(** [vars count total]: the variables [total - 1], ..., [total - count].
    Every use has [count <= total]. *)
Definition vars (count total : nat) : list term := list_init count (fun j => rel (total - 1 - j)).

Definition relevance_of_sort (s : Sort.t) : relevance :=
  match s with Sort.sSProp => Irrelevant | _ => Relevant end.

Definition relevance_eqb (a b : relevance) : bool :=
  match a, b with
  | Relevant, Relevant | Irrelevant, Irrelevant => true
  | _, _ => false
  end.

Definition zero_universe : Universe.t := Universe.of_level Level.lzero.
Definition type1_universe : Universe.t := Universe.succ zero_universe.

(** ** The quotient interface ([quotient_template.ml]) *)

Definition quot_name : lean_name := [NStr "Quot"].
Definition named (s : string) : aname := binder [NStr s].
Definition qprod (s : string) (a b : term) : term := tProd (named s) a b.

Definition quot_arity (u : Sort.t) : term :=
  qprod "α" (tSort u)
    (qprod "r" (qprod "a" (rel 0) (qprod "b" (rel 1) (tSort Sort.sSProp)))
      (tSort u)).

Definition quot_constructor_type (u : Sort.t) (qi : inductive) (us : Instance.t) : term :=
  let '(params, _) := products (quot_arity u) in
  prods params (qprod "a" (rel 1) (app (tInd qi us) [rel 2; rel 1])).

Definition quot_lift_type (u v : Sort.t) (eq : term) (qi : inductive) (us : Instance.t) : term :=
  let '(params, _) := products (quot_arity u) in
  let respect := qprod "a" (rel 3) (qprod "b" (rel 4)
    (qprod "h" (app (rel 4) [rel 1; rel 0])
      (app eq [rel 4; app (rel 3) [rel 2]; app (rel 3) [rel 1]]))) in
  prods params (qprod "β" (tSort v)
    (qprod "f" (qprod "a" (rel 2) (rel 1))
      (qprod "respect" respect (qprod "q" (app (tInd qi us) [rel 4; rel 3]) (rel 3))))).

Definition quot_ind_type (u : Sort.t) (qi : inductive) (us : Instance.t) : term :=
  let '(params, _) := products (quot_arity u) in
  prods params
    (qprod "β" (qprod "q" (app (tInd qi us) [rel 1; rel 0]) (tSort Sort.sSProp))
      (qprod "mk" (qprod "a" (rel 2)
        (app (rel 1) [app (tConstruct qi 0 us) [rel 3; rel 2; rel 0]]))
        (qprod "q" (app (tInd qi us) [rel 3; rel 2]) (app (rel 2) [rel 0])))).

Definition quot_case (qi : inductive) (us : Instance.t) (pars : list term) (selfrel : relevance)
    (preturn c body : term) : term :=
  tCase {| ci_ind := qi; ci_npar := 2; ci_relevance := Relevant |}
    {| puinst := us; pparams := pars; pcontext := [with_relevance (named "q") selfrel];
       preturn := preturn; pinvert := Some [] |} c
    [{| bcontext := [with_relevance (named "a") selfrel]; bbody := body |}].

Definition quot_lift_body (u : Sort.t) (qi : inductive) (us : Instance.t) (ty : term) : term :=
  let '(ds, _) := products ty in
  let pars := [rel 5; rel 4] in
  let body :=
    if Sort.is_sprop u then
      (* Return a proof-valued representative before applying f. This is
         the nonuniform SProp translation used by the existing importer. *)
      app (rel 2) [quot_case qi us pars Irrelevant (rel 6) (rel 0) (rel 0)]
    else quot_case qi us pars Relevant (rel 4) (rel 0) (app (rel 3) [rel 0]) in
  lambdas ds body.

Definition quot_ind_body (u : Sort.t) (qi : inductive) (us : Instance.t) (ty : term) : term :=
  let '(ds, _) := products ty in
  lambdas ds (quot_case qi us [rel 4; rel 3] (relevance_of_sort u)
    (app (rel 3) [rel 0]) (rel 0) (app (rel 2) [rel 0])).
