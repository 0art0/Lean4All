(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.SetModel Require Import ConsistencySpec.

(** * Example (checks the spec predicates, not [wf_ext]): the axioms
    [safe_axiom_type] admits

    Not part of the theorem.  Hand-written declarations of Rocq's [eq],
    [and], [iff], [or], [False], [not], [inhabited] and of Lean's [Eq]
    (Lean's [Prop] read as [SProp]), [Iff] and [Nonempty], and the types of
    the admitted axioms over them, as an exporter produces them.  [safe_axiom_type] accepts each of them and rejects
    false or unsupported statements, statements over blocks of the wrong
    shape and statements read before the declarations they mention.
    Typing (the [wf_ext] of these environments) is not checked here. *)

Definition g_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition g_dummy := tSort Sort.type0.
Definition s0 := Sort.type0.
Definition s1 := Sort.type1.

Definition prod sA sB A B := tProd g_name sA sB A B.
Definition app sB u v := tApp g_name s0 sB g_dummy g_dummy u v.
Definition lam sA sB A t := tLambda g_name sA sB A g_dummy t.

(** ** Declarations *)

Definition kn (s : ident) : kername := (MPfile ["AxiomExamples"], s).

(** [Inductive eq (A : Type) (x : A) : A -> Prop := eq_refl : eq A x x], or
    Lean's [Eq] when [s] is [SProp]. *)
Definition eq_block_at (s sA : sort) :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass g_name s0 (tRel 0); vass g_name s1 (tSort sA)];
     ind_bodies :=
       [{| ind_name := "eq"; ind_indices := [vass g_name s0 (tRel 1)]; ind_sort := s;
           ind_type := g_dummy; ind_type_sort := s1; ind_kelim := Some IntoAny;
           ind_ctors :=
             [{| cstr_name := "eq_refl"; cstr_args := []; cstr_indices := [tRel 0];
                 cstr_type := g_dummy; cstr_arity := 0 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition eq_block (s : sort) := eq_block_at s s0.

(** A block of propositions [I (A B : Prop)] with one constructor whose two
    arguments have the types [a] and [b]. *)
Definition two_field_block (name : ident) (a b : term) :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass g_name s1 (tSort sProp); vass g_name s1 (tSort sProp)];
     ind_bodies :=
       [{| ind_name := name; ind_indices := []; ind_sort := sProp;
           ind_type := g_dummy; ind_type_sort := s1; ind_kelim := Some IntoProp;
           ind_ctors :=
             [{| cstr_name := "intro"; cstr_args := [vass g_name sProp b; vass g_name sProp a];
                 cstr_indices := []; cstr_type := g_dummy; cstr_arity := 2 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

(** [and], and Lean's [Iff] with [mp : a -> b] and [mpr : b -> a]. *)
Definition and_block := two_field_block "and" (tRel 1) (tRel 1).
Definition Iff_block :=
  two_field_block "Iff" (prod sProp sProp (tRel 1) (tRel 1)) (prod sProp sProp (tRel 1) (tRel 3)).

Definition eq_kn := kn "eq".
Definition Eq_kn := kn "Eq".
Definition and_kn := kn "and".
Definition Iff_kn := kn "Iff".
Definition iff_kn := kn "iff".

Definition eqT kn A x y := tInd (mkInd kn 0) [] [A; x; y].
Definition reflT kn A x := tConstruct (mkInd kn 0) 0 [] [A; x].

(** [iff A B := and (A -> B) (B -> A)]. *)
Definition iff_decl :=
  {| cst_type := prod s1 s1 (tSort sProp) (prod s1 s1 (tSort sProp) (tSort sProp));
     cst_body := Some (lam s1 s1 (tSort sProp) (lam s1 s1 (tSort sProp)
       (tInd (mkInd and_kn 0) [] [prod sProp sProp (tRel 1) (tRel 1); prod sProp sProp (tRel 0) (tRel 2)])));
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

(** The declarations, the last one first, as in [global_declarations]. *)
Definition rocq_decls : global_declarations :=
  [(iff_kn, ConstantDecl iff_decl); (and_kn, InductiveDecl and_block); (eq_kn, InductiveDecl (eq_block sProp))].
Definition lean_decls : global_declarations :=
  [(Iff_kn, InductiveDecl Iff_block); (Eq_kn, InductiveDecl (eq_block sSProp))].

(** ** Axiom types (Rocq) *)

Definition Prop_ := tSort sProp.
Definition Type_ := tSort s0.

(** [forall (P : Prop) (p q : P), p = q] *)
Definition proof_irrelevance_ty k :=
  prod s1 sProp Prop_ (prod sProp sProp (tRel 0) (prod sProp sProp (tRel 1) (eqT k (tRel 2) (tRel 1) (tRel 0)))).

(** [forall (U : Type) (x y : U) (p q : x = y), p = q] *)
Definition uip_ty k :=
  prod s1 sProp Type_ (prod s0 sProp (tRel 0) (prod s0 sProp (tRel 1)
    (prod sProp sProp (eqT k (tRel 2) (tRel 1) (tRel 0)) (prod sProp sProp (eqT k (tRel 3) (tRel 2) (tRel 1))
      (eqT k (eqT k (tRel 4) (tRel 3) (tRel 2)) (tRel 1) (tRel 0)))))).

(** [forall (U : Type) (x : U) (p : x = x), p = eq_refl x] *)
Definition uip_refl_ty k :=
  prod s1 sProp Type_ (prod s0 sProp (tRel 0)
    (prod sProp sProp (eqT k (tRel 1) (tRel 0) (tRel 0))
      (eqT k (eqT k (tRel 2) (tRel 1) (tRel 1)) (tRel 0) (reflT k (tRel 2) (tRel 1))))).

(** [forall (U : Type) (x : U) (P : x = x -> Prop), P (eq_refl x) -> forall p : x = x, P p] *)
Definition streicher_k_ty k :=
  prod s1 sProp Type_ (prod s0 sProp (tRel 0)
    (prod s1 sProp (prod sProp s1 (eqT k (tRel 1) (tRel 0) (tRel 0)) Prop_)
      (prod sProp sProp (app s1 (tRel 0) (reflT k (tRel 2) (tRel 1)))
        (prod sProp sProp (eqT k (tRel 3) (tRel 2) (tRel 2)) (app s1 (tRel 2) (tRel 0)))))).

(** [forall P Q : Prop, (P <-> Q) -> P = Q], with Rocq's [iff]. *)
Definition propext_ty :=
  prod s1 sProp Prop_ (prod s1 sProp Prop_
    (prod sProp sProp (app s1 (app s1 (tConst iff_kn []) (tRel 1)) (tRel 0))
      (eqT eq_kn Prop_ (tRel 2) (tRel 1)))).

(** [forall (A : Type) (B : A -> Type) (f g : forall x, B x),
     (forall x, f x = g x) -> f = g], over [eq] declared as [k]. *)
Definition funext_ty k :=
  prod s1 sProp Type_ (prod s1 sProp (prod s0 s1 (tRel 0) Type_)
    (prod s0 sProp (prod s0 s0 (tRel 1) (app s1 (tRel 1) (tRel 0)))
    (prod s0 sProp (prod s0 s0 (tRel 2) (app s1 (tRel 2) (tRel 0)))
    (prod sProp sProp
       (prod s0 sProp (tRel 3) (eqT k (app s1 (tRel 3) (tRel 0)) (app s0 (tRel 2) (tRel 0)) (app s0 (tRel 1) (tRel 0))))
       (eqT k (prod s0 s0 (tRel 4) (app s1 (tRel 4) (tRel 0))) (tRel 2) (tRel 1)))))).

Example rocq_proof_irrelevance : safe_axiom_type false false rocq_decls (proof_irrelevance_ty eq_kn).
Proof. reflexivity. Qed.
Example rocq_uip : safe_axiom_type false false rocq_decls (uip_ty eq_kn).
Proof. reflexivity. Qed.
Example rocq_uip_refl : safe_axiom_type false false rocq_decls (uip_refl_ty eq_kn).
Proof. reflexivity. Qed.
Example rocq_streicher_k : safe_axiom_type false false rocq_decls (streicher_k_ty eq_kn).
Proof. reflexivity. Qed.
Example rocq_propext : safe_axiom_type false false rocq_decls propext_ty.
Proof. reflexivity. Qed.
Example rocq_funext : safe_axiom_type false false rocq_decls (funext_ty eq_kn).
Proof. reflexivity. Qed.

(** ** Axiom types (Lean) *)

(** [propext : forall {a b : Prop}, (a <-> b) -> a = b], Lean's [Prop] read
    as [SProp]. *)
Definition lean_propext_ty :=
  prod s1 sSProp (tSort sSProp) (prod s1 sSProp (tSort sSProp)
    (prod sSProp sSProp (tInd (mkInd Iff_kn 0) [] [tRel 1; tRel 0])
      (eqT Eq_kn (tSort sSProp) (tRel 2) (tRel 1)))).

Example lean_propext : safe_axiom_type false false lean_decls lean_propext_ty.
Proof. reflexivity. Qed.
Example lean_proof_irrelevance : safe_axiom_type false false lean_decls (proof_irrelevance_ty Eq_kn).
Proof. reflexivity. Qed.

(** Lean's [Quot.mk] (a quotient primitive) and [Eq] specialised to an
    argument in [SProp], as the importer emits them. *)
Definition QuotMk_kn := kn "Quot.mk".
Definition SEq_kn := kn "Eq_sprop".
Definition quot_mk_decl :=
  {| cst_type := g_dummy; cst_body := None; cst_universes := Monomorphic_ctx;
     cst_relevance := Relevant; cst_quot := Some QuotMk ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.
Definition lean_quot_decls : global_declarations :=
  (SEq_kn, InductiveDecl (eq_block_at sSProp sSProp)) :: (QuotMk_kn, ConstantDecl quot_mk_decl) :: lean_decls.

Definition mk_app (A r a : term) := app s1 (app s1 (app s1 (tConst QuotMk_kn []) A) r) a.

(** [Quot.sound : forall {α : Type} {r : α -> α -> Prop} {a b : α}, r a b ->
    Eq (Quot α r) (Quot.mk α r a) (Quot.mk α r b)]; the type argument of
    [Eq] is not read. *)
Definition lean_quot_sound_ty :=
  prod s1 sSProp Type_ (prod s1 sSProp (prod s0 s1 (tRel 0) (prod s0 s1 (tRel 1) (tSort sSProp)))
    (prod s0 sSProp (tRel 1) (prod s0 sSProp (tRel 2)
      (prod sSProp sSProp (app s1 (app s1 (tRel 2) (tRel 1)) (tRel 0))
        (eqT Eq_kn g_dummy (mk_app (tRel 4) (tRel 3) (tRel 2)) (mk_app (tRel 4) (tRel 3) (tRel 1))))))).

Example lean_quot_sound : safe_axiom_type false false lean_quot_decls lean_quot_sound_ty.
Proof. reflexivity. Qed.

(** [forall α r (a b : α), Quot.mk α r a = Quot.mk α r b], without the
    hypothesis [r a b], false in the model. *)
Example reject_quot_all_equal :
  safe_axiom_type false false lean_quot_decls
    (prod s1 sSProp Type_ (prod s1 sSProp (prod s0 s1 (tRel 0) (prod s0 s1 (tRel 1) (tSort sSProp)))
      (prod s0 sSProp (tRel 1) (prod s0 sSProp (tRel 2)
        (eqT Eq_kn g_dummy (mk_app (tRel 3) (tRel 2) (tRel 1)) (mk_app (tRel 3) (tRel 2) (tRel 0)))))))
  = false.
Proof. reflexivity. Qed.

(** [Quot.sound] at [α : SProp]: an equality of two proofs of a proposition,
    under propositional hypotheses. *)
Example lean_quot_sound_sprop :
  safe_axiom_type false false lean_quot_decls
    (prod s1 sSProp (tSort sSProp) (prod s1 sSProp (prod sSProp s1 (tRel 0) (prod sSProp s1 (tRel 1) (tSort sSProp)))
      (prod sSProp sSProp (tRel 1) (prod sSProp sSProp (tRel 2)
        (prod sSProp sSProp (app s1 (app s1 (tRel 2) (tRel 1)) (tRel 0))
          (eqT SEq_kn (tRel 4) (tRel 2) (tRel 1))))))).
Proof. reflexivity. Qed.

(** An equality at a type in a non-propositional sort is not of that shape. *)
Example reject_eq_type :
  safe_axiom_type false false lean_quot_decls
    (prod s1 sSProp Type_ (prod s0 sSProp (tRel 0) (prod s0 sSProp (tRel 1) (eqT Eq_kn (tRel 2) (tRel 1) (tRel 0)))))
  = false.
Proof. reflexivity. Qed.

(** ** Rejected types *)

(** [forall P : Prop, P] *)
Example reject_false : safe_axiom_type false false rocq_decls (prod s1 sProp Prop_ (tRel 0)) = false.
Proof. reflexivity. Qed.

(** [forall (U : Type) (x y : U), x = y], false in the model. *)
Example reject_all_equal :
  safe_axiom_type false false rocq_decls
    (prod s1 sProp Type_ (prod s0 sProp (tRel 0) (prod s0 sProp (tRel 1) (eqT eq_kn (tRel 2) (tRel 1) (tRel 0)))))
  = false.
Proof. reflexivity. Qed.

(** Proof irrelevance for a type: [forall (P : Type) (p q : P), p = q]. *)
Example reject_type_irrelevance :
  safe_axiom_type false false rocq_decls
    (prod s1 sProp Type_ (prod s0 sProp (tRel 0) (prod s0 sProp (tRel 1) (eqT eq_kn (tRel 2) (tRel 1) (tRel 0)))))
  = false.
Proof. reflexivity. Qed.

(** UIP over an equality in [Type] (a type of paths). *)
Definition paths_kn := kn "paths".
Example reject_paths_uip :
  safe_axiom_type false false ((paths_kn, InductiveDecl (eq_block s0)) :: rocq_decls) (uip_ty paths_kn) = false.
Proof. reflexivity. Qed.

(** Functional extensionality over an equality in [Type]. *)
Example reject_paths_funext :
  safe_axiom_type false false ((paths_kn, InductiveDecl (eq_block s0)) :: rocq_decls) (funext_ty paths_kn) = false.
Proof. reflexivity. Qed.

(** Functional extensionality with [f] and [g] annotated in different
    universes. *)
Example reject_funext_annotations :
  safe_axiom_type false false rocq_decls
    (prod s1 sProp Type_ (prod s1 sProp (prod s0 s1 (tRel 0) Type_)
      (prod s0 sProp (prod s0 s0 (tRel 1) (app s1 (tRel 1) (tRel 0)))
      (prod s0 sProp (prod s1 s0 (tRel 2) (app s1 (tRel 2) (tRel 0)))
      (prod sProp sProp
         (prod s0 sProp (tRel 3) (eqT eq_kn (app s1 (tRel 3) (tRel 0)) (app s0 (tRel 2) (tRel 0)) (app s0 (tRel 1) (tRel 0))))
         (eqT eq_kn (prod s0 s0 (tRel 4) (app s1 (tRel 4) (tRel 0))) (tRel 2) (tRel 1)))))))
  = false.
Proof. reflexivity. Qed.

(** A product read as a function space, not as a proposition. *)
Example reject_relevant_product :
  safe_axiom_type false false rocq_decls
    (prod s1 s0 Prop_ (prod sProp sProp (tRel 0) (prod sProp sProp (tRel 1) (eqT eq_kn (tRel 2) (tRel 1) (tRel 0)))))
  = false.
Proof. reflexivity. Qed.

(** A block named [eq] of another shape (here [and]). *)
Example reject_wrong_eq :
  safe_axiom_type false false [(eq_kn, InductiveDecl and_block)] (proof_irrelevance_ty eq_kn) = false.
Proof. reflexivity. Qed.

(** The name does not matter: [eq] declared as [foo]. *)
Example accept_renamed :
  safe_axiom_type false false [(kn "foo", InductiveDecl (eq_block sProp))] (proof_irrelevance_ty (kn "foo")).
Proof. reflexivity. Qed.

(** Propositional extensionality with [iff] replaced by [and]. *)
Example reject_propext_and :
  safe_axiom_type false false rocq_decls
    (prod s1 sProp Prop_ (prod s1 sProp Prop_
      (prod sProp sProp (tInd (mkInd and_kn 0) [] [tRel 1; tRel 0]) (eqT eq_kn Prop_ (tRel 2) (tRel 1)))))
  = false.
Proof. reflexivity. Qed.

(** ** Excluded middle *)

Definition or_kn := kn "or".
Definition False_kn := kn "False".
Definition not_kn := kn "not".

(** [or] with [or_introl : A -> or A B] and [or_intror : B -> or A B]. *)
Definition or_block :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass g_name s1 (tSort sProp); vass g_name s1 (tSort sProp)];
     ind_bodies :=
       [{| ind_name := "or"; ind_indices := []; ind_sort := sProp;
           ind_type := g_dummy; ind_type_sort := s1; ind_kelim := Some IntoProp;
           ind_ctors :=
             [{| cstr_name := "or_introl"; cstr_args := [vass g_name sProp (tRel 1)];
                 cstr_indices := []; cstr_type := g_dummy; cstr_arity := 1 |};
              {| cstr_name := "or_intror"; cstr_args := [vass g_name sProp (tRel 0)];
                 cstr_indices := []; cstr_type := g_dummy; cstr_arity := 1 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition False_block :=
  {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
     ind_bodies :=
       [{| ind_name := "False"; ind_indices := []; ind_sort := sProp;
           ind_type := g_dummy; ind_type_sort := s1; ind_kelim := Some IntoAny;
           ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition FalseT := tInd (mkInd False_kn 0) [] [].

(** [not A := A -> False]. *)
Definition not_decl :=
  {| cst_type := prod s1 s1 (tSort sProp) (tSort sProp);
     cst_body := Some (lam s1 s1 (tSort sProp) (prod sProp sProp (tRel 0) FalseT));
     cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

Definition classical_decls : global_declarations :=
  [(not_kn, ConstantDecl not_decl); (False_kn, InductiveDecl False_block); (or_kn, InductiveDecl or_block)]
  ++ rocq_decls.

(** [forall P : Prop, P \/ ~ P], with [~ P] given as [N]. *)
Definition classic_ty N := prod s1 sProp Prop_ (tInd (mkInd or_kn 0) [] [tRel 0; N]).
Definition notP := app s1 (tConst not_kn []) (tRel 0).

Example classic_em : safe_axiom_type true false classical_decls (classic_ty notP).
Proof. reflexivity. Qed.
Example classic_em_unfolded : safe_axiom_type true false classical_decls (classic_ty (prod sProp sProp (tRel 0) FalseT)).
Proof. reflexivity. Qed.
Example reject_classic_intuitionistic : safe_axiom_type false false classical_decls (classic_ty notP) = false.
Proof. reflexivity. Qed.

(** [forall P : Prop, P \/ P] is rejected. *)
Example reject_classic_or_self : safe_axiom_type true false classical_decls (classic_ty (tRel 0)) = false.
Proof. reflexivity. Qed.

(** ** The axiom of choice *)

Definition Nonempty_kn := kn "Nonempty".
Definition inhabited_kn := kn "inhabited".

(** [Nonempty (A : Sort u) : s := intro : A -> Nonempty A] at a parameter
    of type [tSort sA], with the field annotated [sA]: Lean's [Nonempty]
    at a universe parameter in [Type] ([s] is [SProp], elimination into
    [SProp] only), Rocq's [inhabited] ([s] is [Prop]), or Lean's
    [Nonempty.{0}] ([sA] is [SProp], any elimination).  [args] are the
    constructor's fields, [idx] the indices: one field [A], no index, for
    the real declarations. *)
Definition nonempty_block_gen (s sA : sort) (kelim : allowed_eliminations) (args : context) (idx : context)
    (ctors_extra : list constructor_body) :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1;
     ind_params := [vass g_name s1 (tSort sA)];
     ind_bodies :=
       [{| ind_name := "Nonempty"; ind_indices := idx; ind_sort := s;
           ind_type := g_dummy; ind_type_sort := s1; ind_kelim := Some kelim;
           ind_ctors :=
             {| cstr_name := "intro"; cstr_args := args; cstr_indices := [];
                cstr_type := g_dummy; cstr_arity := #|args| |} :: ctors_extra;
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition nonempty_block (s sA : sort) (kelim : allowed_eliminations) :=
  nonempty_block_gen s sA kelim [vass g_name sA (tRel 0)] [] [].

Definition choice_decls : global_declarations :=
  [(Nonempty_kn, InductiveDecl (nonempty_block sSProp s0 IntoSProp));
   (inhabited_kn, InductiveDecl (nonempty_block sProp s0 IntoProp))] ++ classical_decls.

(** [forall (A : Sort sA), N A -> A], the binder of [A] annotated [sA1],
    the premise [sN], the codomains [sB1] (outer) and [sB2] (inner), as
    the exporter annotates it: [Classical.choice : forall {α : Sort u},
    Nonempty α -> α] at [u] in [Type] is [choice_ty Nonempty_kn s1 s0
    s0 sSProp s0]. *)
Definition choice_ty k sA1 sA sB1 sN sB2 :=
  prod sA1 sB1 (tSort sA) (prod sN sB2 (tInd (mkInd k 0) [] [tRel 0]) (tRel 1)).

(** Lean's [Classical.choice], and Rocq's [forall A : Type, inhabited A -> A]. *)
Example lean_choice : safe_axiom_type true true choice_decls (choice_ty Nonempty_kn s1 s0 s0 sSProp s0).
Proof. reflexivity. Qed.
Example rocq_choice : safe_axiom_type true true choice_decls (choice_ty inhabited_kn s1 s0 s0 sProp s0).
Proof. reflexivity. Qed.

(** Lean's [Classical.choice.{0} : forall α : SProp, Nonempty α -> α], a
    true proposition over [Nonempty.{0}]. *)
Definition Nonempty0_kn := kn "Nonempty0".
Definition choice0_decls : global_declarations :=
  (Nonempty0_kn, InductiveDecl (nonempty_block sSProp sSProp IntoAny)) :: choice_decls.

Example lean_choice0 :
  safe_axiom_type true true choice0_decls (choice_ty Nonempty0_kn s1 sSProp sSProp sSProp sSProp).
Proof. reflexivity. Qed.

(** Choice is admitted only with [ac]. *)
Example reject_choice_classical :
  safe_axiom_type true false choice_decls (choice_ty Nonempty_kn s1 s0 s0 sSProp s0) = false.
Proof. reflexivity. Qed.
Example reject_choice_intuitionistic :
  safe_axiom_type false false choice_decls (choice_ty Nonempty_kn s1 s0 s0 sSProp s0) = false.
Proof. reflexivity. Qed.

(** Near misses, rejected with [ac]: a premise without the field ([forall
    A : Type, True -> A]), with two constructors, with an index, or in
    [Type]; the premise annotated as relevant; a relevant codomain under a
    propositional one; the premise returned instead of [A]; and [forall A
    : Type, A]. *)
Definition bad_kn := kn "bad".
Definition with_bad (mdecl : mutual_inductive_body) : global_declarations :=
  (bad_kn, InductiveDecl mdecl) :: choice_decls.
Definition bad_choice_ty := choice_ty bad_kn s1 s0 s0 sProp s0.

Example reject_choice_no_field :
  safe_axiom_type true true (with_bad (nonempty_block_gen sProp s0 IntoProp [] [] [])) bad_choice_ty = false.
Proof. reflexivity. Qed.
Example reject_choice_two_ctors :
  safe_axiom_type true true
    (with_bad (nonempty_block_gen sProp s0 IntoProp [vass g_name s0 (tRel 0)] []
       [{| cstr_name := "intro2"; cstr_args := [vass g_name s0 (tRel 0)]; cstr_indices := [];
           cstr_type := g_dummy; cstr_arity := 1 |}]))
    bad_choice_ty = false.
Proof. reflexivity. Qed.
Example reject_choice_index :
  safe_axiom_type true true
    (with_bad (nonempty_block_gen sProp s0 IntoProp [vass g_name s0 (tRel 0)] [vass g_name s0 (tRel 0)] []))
    bad_choice_ty = false.
Proof. reflexivity. Qed.
Example reject_choice_type_wrapper :
  safe_axiom_type true true (with_bad (nonempty_block s0 s0 IntoAny)) (choice_ty bad_kn s1 s0 s0 s0 s0) = false.
Proof. reflexivity. Qed.
Example reject_choice_relevant_premise :
  safe_axiom_type true true choice_decls (choice_ty inhabited_kn s1 s0 s0 s0 s0) = false.
Proof. reflexivity. Qed.
Example reject_choice_mixed_sorts :
  safe_axiom_type true true choice_decls (choice_ty inhabited_kn s1 s0 sProp sProp s0) = false.
Proof. reflexivity. Qed.
Example reject_choice_prop_of_type :
  safe_axiom_type true true choice_decls (choice_ty inhabited_kn s1 s0 sProp sProp sProp) = false.
Proof. reflexivity. Qed.
Example reject_choice_returns_premise :
  safe_axiom_type true true choice_decls
    (prod s1 s0 Type_ (prod sProp sProp (tInd (mkInd inhabited_kn 0) [] [tRel 0]) (tRel 0))) = false.
Proof. reflexivity. Qed.
Example reject_choice_any :
  safe_axiom_type true true choice_decls (prod s1 s0 Type_ (tRel 0)) = false.
Proof. reflexivity. Qed.

(** ** Indefinite description *)

Definition ex_kn := kn "ex".
Definition sig_kn := kn "sig".

(** [ex] ([s] is [Prop]) and [sig] ([s] is [Type]): [I (A : Type) (P : A ->
    Prop) : s := intro : forall x : A, P x -> I A P]. *)
Definition sigma_block (name : ident) (s : sort) (kelim : allowed_eliminations) (sP : sort) :=
  {| ind_finite := Finite; ind_npars := 2; ind_npars_rec := 2;
     ind_params := [vass g_name s1 (prod s0 s1 (tRel 0) (tSort sP)); vass g_name s1 Type_];
     ind_bodies :=
       [{| ind_name := name; ind_indices := []; ind_sort := s;
           ind_type := g_dummy; ind_type_sort := s1; ind_kelim := Some kelim;
           ind_ctors :=
             [{| cstr_name := "intro"; cstr_args := [vass g_name sP (app s1 (tRel 1) (tRel 0)); vass g_name s0 (tRel 1)];
                 cstr_indices := []; cstr_type := g_dummy; cstr_arity := 2 |}];
           ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Monomorphic_ctx; ind_variance := None |}.

Definition description_decls : global_declarations :=
  [(sig_kn, InductiveDecl (sigma_block "sig" s0 IntoAny sProp));
   (ex_kn, InductiveDecl (sigma_block "ex" sProp IntoProp sProp))] ++ choice_decls.

Definition exT A P := tInd (mkInd ex_kn 0) [] [A; P].
Definition sigT A P := tInd (mkInd sig_kn 0) [] [A; P].

(** [forall (A : Type) (P : A -> Prop), (exists x, P x) -> {x : A | P x}],
    Rocq's [constructive_indefinite_description], with the premise [H]
    and the conclusion [C] under [P; A]. *)
Definition description_ty_gen H C :=
  prod s1 s0 Type_ (prod s1 s0 (prod s0 s1 (tRel 0) Prop_) (prod sProp s0 H C)).
Definition indefinite_description_ty := description_ty_gen (exT (tRel 1) (tRel 0)) (sigT (tRel 2) (tRel 1)).

(** [forall (A : Type) (P : A -> Prop), inhabited A ->
     {x : A | (exists x, P x) -> P x}], Rocq's [epsilon_statement], with
    the predicate of the [sig] given as [Q]. *)
Definition epsilon_ty_gen Q :=
  description_ty_gen (tInd (mkInd inhabited_kn 0) [] [tRel 1]) (sigT (tRel 2) (lam s0 s1 (tRel 2) Q)).
Definition epsilon_ty :=
  epsilon_ty_gen (prod sProp sProp (exT (tRel 3) (tRel 2)) (app s1 (tRel 3) (tRel 1))).

Example rocq_indefinite_description : safe_axiom_type true true description_decls indefinite_description_ty.
Proof. reflexivity. Qed.
Example rocq_epsilon : safe_axiom_type true true description_decls epsilon_ty.
Proof. reflexivity. Qed.
Example reject_indefinite_description_classical :
  safe_axiom_type true false description_decls indefinite_description_ty = false.
Proof. reflexivity. Qed.
Example reject_epsilon_classical : safe_axiom_type true false description_decls epsilon_ty = false.
Proof. reflexivity. Qed.

(** Near misses, rejected with [ac]: [{x | P x} -> {x | P x}] (premise of
    the wrong shape), [(exists x, P x) -> exists x, P x] read as relevant,
    a predicate [P : A -> Type], an [ex] in [Type]; [inhabited A -> {x | P
    x}], false, and [inhabited A -> {x | P x -> (exists x, P x)}], the
    implication reversed. *)
Example reject_description_sig_premise :
  safe_axiom_type true true description_decls (description_ty_gen (sigT (tRel 1) (tRel 0)) (sigT (tRel 2) (tRel 1)))
  = false.
Proof. reflexivity. Qed.
Example reject_description_ex_conclusion :
  safe_axiom_type true true description_decls (description_ty_gen (exT (tRel 1) (tRel 0)) (exT (tRel 2) (tRel 1)))
  = false.
Proof. reflexivity. Qed.
Example reject_description_type_predicate :
  safe_axiom_type true true description_decls
    (prod s1 s0 Type_ (prod s1 s0 (prod s0 s1 (tRel 0) Type_)
      (prod sProp s0 (exT (tRel 1) (tRel 0)) (sigT (tRel 2) (tRel 1))))) = false.
Proof. reflexivity. Qed.
Example reject_description_relevant_ex :
  safe_axiom_type true true ((ex_kn, InductiveDecl (sigma_block "ex" s0 IntoAny sProp)) :: description_decls)
    indefinite_description_ty = false.
Proof. reflexivity. Qed.
Example reject_epsilon_no_implication :
  safe_axiom_type true true description_decls (epsilon_ty_gen (app s1 (tRel 2) (tRel 0))) = false.
Proof. reflexivity. Qed.
Example reject_epsilon_reversed :
  safe_axiom_type true true description_decls
    (epsilon_ty_gen (prod sProp sProp (app s1 (tRel 2) (tRel 0)) (exT (tRel 4) (tRel 3)))) = false.
Proof. reflexivity. Qed.

(** ** Whole environments *)

Definition ax (T : term) : constant_body :=
  {| cst_type := T; cst_body := None; cst_universes := Monomorphic_ctx; cst_relevance := Relevant; cst_quot := None ; cst_height := 0; cst_abbrev := false; cst_opaque := false  |}.

Definition axioms_env : global_env :=
  {| universes := ContextSet.empty; retroknowledge := Retroknowledge.empty;
     declarations :=
       [(kn "funext", ConstantDecl (ax (funext_ty eq_kn)));
        (kn "propext", ConstantDecl (ax propext_ty));
        (kn "K", ConstantDecl (ax (streicher_k_ty eq_kn)));
        (kn "UIP_refl", ConstantDecl (ax (uip_refl_ty eq_kn)));
        (kn "UIP", ConstantDecl (ax (uip_ty eq_kn)));
        (kn "proof_irrelevance", ConstantDecl (ax (proof_irrelevance_ty eq_kn)))] ++ rocq_decls |}.

Example axioms_env_safe : safe_axioms axioms_env.
Proof. repeat split; intros h; try discriminate h; intros _; vm_compute; reflexivity. Qed.

Example axioms_env_not_axiom_free : ~ axiom_free axioms_env.
Proof. intros h. inversion h as [|? ? hd]. exact (hd eq_refl eq_refl). Qed.

(** An axiom is read in the declarations before it. *)
Example axiom_before_eq :
  ~ safe_axioms {| universes := ContextSet.empty; retroknowledge := Retroknowledge.empty;
                   declarations := [(eq_kn, InductiveDecl (eq_block sProp));
                                    (kn "pi", ConstantDecl (ax (proof_irrelevance_ty eq_kn)))] |}.
Proof. intros [h _]. specialize (h eq_refl eq_refl). vm_compute in h. discriminate h. Qed.

Definition classical_env : global_env :=
  {| universes := ContextSet.empty; retroknowledge := Retroknowledge.empty;
     declarations := (kn "classic", ConstantDecl (ax (classic_ty notP))) :: classical_decls |}.

Example classical_env_safe : classical_safe_axioms classical_env.
Proof. repeat split; intros h; first [discriminate h|vm_compute; reflexivity]. Qed.

Example classical_env_not_safe : ~ safe_axioms classical_env.
Proof. intros [h _]. specialize (h eq_refl eq_refl). vm_compute in h. discriminate h. Qed.

Definition choice_env : global_env :=
  {| universes := ContextSet.empty; retroknowledge := Retroknowledge.empty;
     declarations :=
       [(kn "epsilon_statement", ConstantDecl (ax epsilon_ty));
        (kn "constructive_indefinite_description", ConstantDecl (ax indefinite_description_ty));
        (kn "choice", ConstantDecl (ax (choice_ty Nonempty_kn s1 s0 s0 sSProp s0)));
        (kn "classic", ConstantDecl (ax (classic_ty notP)))] ++ description_decls |}.

Example choice_env_safe : choice_safe_axioms choice_env.
Proof. repeat split; intros h; first [discriminate h|vm_compute; reflexivity]. Qed.

Example choice_env_not_classical : ~ classical_safe_axioms choice_env.
Proof. intros [h _]. specialize (h eq_refl eq_refl). vm_compute in h. discriminate h. Qed.
