(* Distributed under the terms of the MIT license. *)
(** * The quoting plugin, against this tree's Template AST

    The plugin's OCaml side builds terms of [Ast.term] and declarations of
    [Ast.Env.global_env] directly, so nothing checks it but these tests: a
    quoted term that typechecks here is a term the elaborator can take.
    Template syntax is UNANNOTATED here, [TemplateBasicAst] rather than the
    sort-carrying records of the annotated syntax, which is what the
    elaborator adds, so the quoter targets the same records as upstream. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Import Ast.
Set Default Goal Selector "!".

(** A term with no environment around it. *)
MetaRocq Quote Definition quoted_zero := 0.
Check (quoted_zero : Ast.term).

MetaRocq Quote Definition quoted_identity := (fun x : nat => x).
Check (quoted_identity : Ast.term).

(** A sort, a product and an application. *)
MetaRocq Quote Definition quoted_arrow := (nat -> nat).
MetaRocq Quote Definition quoted_app := (S 0).
MetaRocq Quote Definition quoted_sort := Type.

(** Quoting recursively returns the environment the term needs, which is
    what the checker takes: every declaration in it carries its sort. *)
MetaRocq Quote Recursively Definition quoted_nat := nat.
Check (quoted_nat : Ast.Env.program).
Check (fst quoted_nat : Ast.Env.global_env).

(** An inductive with parameters and indices, so the quoted parameter
    context, the arity's sort and the constructor contexts are all exercised. *)
MetaRocq Quote Recursively Definition quoted_vector := Vector.t.

(** A record with primitive projections, for [proj_sort]. *)
Set Primitive Projections.
Record point := { px : nat ; py : nat }.
MetaRocq Quote Recursively Definition quoted_point := point.

(** A polymorphic constant exercises quotation of an abstract universe context. *)
Polymorphic Definition universe_identity@{u} (A : Type@{u}) (x : A) := x.
MetaRocq Quote Recursively Definition quoted_universe_identity := universe_identity.
Check (quoted_universe_identity : Ast.Env.program).

Polymorphic Inductive universe_box@{u} (A : Type@{u}) : Type@{u} :=
| make_universe_box : A -> universe_box A.
MetaRocq Quote Recursively Definition quoted_universe_box := universe_box.
Check (quoted_universe_box : Ast.Env.program).

(** Recursive quotation must retain access to opaque bodies, both in
    vernacular commands and in the tactic entry point. *)
Lemma opaque_quote_test : 0 = 0.
Proof. reflexivity. Qed.
MetaRocq Quote Recursively Definition quoted_opaque := opaque_quote_test.
MetaRocq Run
  (TemplateMonad.Core.tmBind (TemplateMonad.Core.tmQuoteRec opaque_quote_test)
    (TemplateMonad.Core.tmDefinition "quoted_opaque_run")).
Definition quoted_opaque_tactic : Ast.Env.program := <# opaque_quote_test #>.
Example opaque_quote_entry_points_agree :
  quoted_opaque = quoted_opaque_run /\ quoted_opaque = quoted_opaque_tactic.
Proof. split; reflexivity. Qed.

(** A match that Rocq reduces by definitional UIP stores the indices of its
    scrutinee's type ([CaseInvert]); the quoted predicate keeps them. *)
Set Definitional UIP.
Inductive seq {A : Type} (a : A) : A -> SProp := srefl : seq a a.
MetaRocq Quote Definition quoted_inverted_match :=
  (fun (n : nat) (e : seq 0 n) => match e in seq _ m return nat with srefl => 0 end).
Example quoted_inverted_match_stores_indices :
  match quoted_inverted_match with
  | tLambda _ _ (tLambda _ _ (tCase _ p _ _)) => p.(pinvert)
  | _ => None
  end = Some [tRel 1].
Proof. reflexivity. Qed.
(** Every other match stores them too, as Rocq4All's direct checker needs;
    unquoting keeps [CaseInvert] only where Rocq inverts. *)
MetaRocq Quote Definition quoted_plain_match :=
  (fun n : nat => match n with 0 => 0 | S m => m end).
Example quoted_plain_match_stores_indices :
  match quoted_plain_match with
  | tLambda _ _ (tCase _ p _ _) => p.(pinvert)
  | _ => None
  end = Some [].
Proof. reflexivity. Qed.
MetaRocq Quote Definition quoted_indexed_match :=
  (fun (n : nat) (e : 0 = n) => match e in eq _ m return nat with eq_refl => n end).
Example quoted_indexed_match_stores_indices :
  match quoted_indexed_match with
  | tLambda _ _ (tLambda _ _ (tCase _ p _ _)) => p.(pinvert)
  | _ => None
  end = Some [tRel 1].
Proof. reflexivity. Qed.
MetaRocq Unquote Definition unquoted_plain_match := quoted_plain_match.
MetaRocq Unquote Definition unquoted_indexed_match := quoted_indexed_match.
MetaRocq Unquote Definition unquoted_inverted_match := quoted_inverted_match.

(* Type queries used by annotation recovery must preserve universe expressions.
   Ltac [type of Set] refreshes its upper universe; this query returns Type_1
   directly, whose only level is Set. *)
Definition quoted_exact_type_of_set : Ast.term :=
  ltac:(quote_type_of_term Set ltac:(fun ty => exact ty)).
Example quote_type_does_not_refresh_universes :
  match quoted_exact_type_of_set with
  | tSort (sType u) => LevelSet.elements (Universe.levels u)
  | _ => []
  end = [Level.lzero].
Proof. vm_compute. reflexivity. Qed.

Definition quote_query_alias (A : Set) := A.
Definition quoted_head_below_telescope : Ast.term :=
  ltac:(quote_head_under_products 1
    (forall x : quote_query_alias nat, quote_query_alias nat)
    ltac:(fun ty => exact ty)).
Example quote_head_preserves_context_types :
  match quoted_head_below_telescope with
  | tProd _ (tApp (tConst _ _) _) (tInd _ _) => true
  | _ => false
  end = true.
Proof. reflexivity. Qed.

(** Total parameters and the recursively uniform prefix are distinct metadata. *)
Inductive quote_nonuniform (A B : Type) : Type :=
| quote_nonuniform_stop : quote_nonuniform A B
| quote_nonuniform_step : quote_nonuniform A nat -> quote_nonuniform A B.
MetaRocq Quote Recursively Definition quoted_nonuniform := quote_nonuniform.
Definition quoted_parameter_counts (p : Ast.Env.program) :=
  match p.1.(Ast.Env.declarations) with
  | (_, Ast.Env.InductiveDecl md) :: _ =>
      Some (md.(Ast.Env.ind_npars), md.(Ast.Env.ind_npars_rec))
  | _ => None
  end.
Example quote_nonuniform_prefix : quoted_parameter_counts quoted_nonuniform = Some (2, 1).
Proof. reflexivity. Qed.
Example quote_uniform_prefix : quoted_parameter_counts quoted_vector = Some (1, 1).
Proof. reflexivity. Qed.
