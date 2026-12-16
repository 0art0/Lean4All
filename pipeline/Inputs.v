(* Distributed under the terms of the MIT license. *)
(** * Test inputs of the extracted pipeline

    [export_tests] prints, with the extracted [print_env] of the
    [rocq4all] dialect ([ExportJsonEnv]), the environments
    the test suites quote, environments quoted here, two ill-typed
    environments, and a synthetic environment whose size is a parameter.
    The test inputs thus come from the verified printer.  Each test states
    the checker flags it runs with ([sprop] or [prop], see [Driver]) and
    its expected verdict; [run_tests.sh] reads them from the manifest that
    [export_tests.exe] writes.

    The extraction command for the executable is here too, so that
    [checker.exe] does not link the test data. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames Universes BasicAst NatRegistration.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICNatRegistrationBridgeTests.
From MetaRocq.PCUIC Require PCUICNatLiteralCheckedFieldTests.
From MetaRocq.Template Require Import TemplateNatRegistration TemplateLiteralValidation.
From MetaRocq.Export Require ExportJsonEnv ExportTests SortMonomorphisationTests ImportUnified LeanCompactMatcher LeanCompactTable LeanCompactExpr LeanCompactParse.
From MetaRocq.Pipeline Require Import Driver.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateNatArithmeticSchedulingTests.
From MetaRocq.UntypedSafeChecker Require UntypedOpaqueTests.
From MetaRocq.SafeChecker Require TemplateConversionDeltaPreferenceTests.
Import ListNotations.
Local Open Scope bs_scope.

Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition nat_ind : inductive := {| inductive_mind := nat_kn; inductive_ind := 0 |}.

(** [nat]'s environment extended by one constant. *)
Definition nat_with (name : ident) (ty : Ast.term) (body : option Ast.term) :
    Ast.Env.global_env :=
  let Σ := ExportTests.quoted_nat.1 in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := ((MPfile ["Driver"], name),
       Ast.Env.ConstantDecl {| Ast.Env.cst_type := ty; Ast.Env.cst_body := body;
         Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant;
         Ast.Env.cst_quot := None ; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |})
       :: Σ.(Ast.Env.declarations);
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

(** Quoted environments: a definition with binders and a sort, an
    inductive, a definition using it, template inductives at their default
    universes ([list], [prod]) and an indexed family whose arity concludes
    in a global level ([nbox]). *)
Definition identity_on_sorts := fun (A : Type) (x : A) => x.
MetaRocq Quote Recursively Definition quoted_identity := identity_on_sorts.
MetaRocq Quote Recursively Definition quoted_nat := nat.
Definition two : nat := S (S O).
MetaRocq Quote Recursively Definition quoted_two := two.
MetaRocq Quote Recursively Definition quoted_list := list.
MetaRocq Quote Recursively Definition quoted_prod := prod.
Inductive nbox : nat -> Type := nmk : nbox 0.
MetaRocq Quote Recursively Definition quoted_nbox := nbox.

(** Conversion by eta: function eta and record eta in a dependent type
    ([witness] is accepted at the declared type only up to eta). *)
Definition function_eta_check (A : Set) (P : (A -> A) -> Set)
    (f : A -> A) (witness : P f) : P (fun x => f x) := witness.
MetaRocq Quote Recursively Definition quoted_function_eta := function_eta_check.
Set Primitive Projections.
Record EtaRecord : Set := make_eta_record { eta_field : nat }.
Unset Primitive Projections.
Definition record_eta_check (P : EtaRecord -> Set) (r : EtaRecord)
    (witness : P r) : P (make_eta_record (eta_field r)) := witness.
MetaRocq Quote Recursively Definition quoted_record_eta := record_eta_check.

(** An equality in SProp eliminated into Set (definitional UIP). *)
Set Definitional UIP.
Inductive StrictEq (A : Set) (x : A) : A -> SProp :=
| strict_refl : StrictEq A x x.
Definition sprop_transport_check (A : Set) (P : A -> Set) (x y : A)
    (e : StrictEq A x y) (value : P x) : P y :=
  match e in StrictEq _ _ z return P z with
  | strict_refl => value
  end.
Unset Definitional UIP.
MetaRocq Quote Recursively Definition quoted_sprop_transport := sprop_transport_check.

(** Positivity through a constructor argument whose type applies a
    function returning, under an unused [let], a sort. *)
Universe positivity_cache_type positivity_cache_result.
Constraint positivity_cache_result < positivity_cache_type.
Inductive PositivityCacheLet : Type@{positivity_cache_type} :=
| make_positivity_cache_let
    (A : Type@{positivity_cache_result})
    (f : forall X : Type@{positivity_cache_result},
      let unused : Type@{positivity_cache_type} := PositivityCacheLet
      in Type@{positivity_cache_result})
    (value : f A) : PositivityCacheLet.
MetaRocq Quote Recursively Definition quoted_positivity_cache := PositivityCacheLet.
Inductive NestedPositivityCacheLet : Type@{positivity_cache_type} :=
| make_nested_positivity_cache_let
    (A : Type@{positivity_cache_result})
    (f : forall X Y : Type@{positivity_cache_result},
      let unused : Type@{positivity_cache_type} := NestedPositivityCacheLet
      in Type@{positivity_cache_result})
    (value : f A A) : NestedPositivityCacheLet.
MetaRocq Quote Recursively Definition quoted_nested_positivity_cache := NestedPositivityCacheLet.


(** The literal rule uses a Type1 Nat-shaped family.  Quoted Rocq [nat]
    lives in Set, so keep its separate negative control instead of using
    an unsupported declaration for these positive execution tests. *)
Definition native_ind := mkInd PCUICNatRegistrationTests.nr_nat 0.
Definition native_with (name : ident) (ty : Ast.term) (body : option Ast.term) : Ast.Env.global_env :=
 let Σ := ExportTests.quoted_nat.1 in
 {| Ast.Env.universes := Σ.(Ast.Env.universes);
    Ast.Env.retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty;
    Ast.Env.declarations :=
     [((MPfile ["Driver"],name), Ast.Env.ConstantDecl
       {| Ast.Env.cst_type := ty; Ast.Env.cst_body := body;
          Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant;
          Ast.Env.cst_quot := None; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |});
      (PCUICNatRegistrationTests.nr_nat, Ast.Env.InductiveDecl PCUICNatRegistrationBridgeTests.tr_nat)] |}.
(** Native elimination and mixed constructor conversion are exercised through
    dependent result types, so acceptance cannot follow just from Nat typing. *)
Definition native_nat (n : N) := Ast.tNat native_ind (NatLit.of_N n).
(** A cast keeps the sorting obligation that erasing PCUIC lifts alone would
    lose. Identity sort casts fit the Type1 Nat header; a higher target sort
    would also change the constructor-smallness obligation. The arity cast
    erases to the same recursive field, but its original typing must fail. *)
Definition native_field_name name : aname :=
 {| binder_name := nNamed name; binder_relevance := Relevant |}.
Definition native_field_cast target := Ast.tCast (Ast.tRel 0) Cast target.
Definition native_field_nat field : Ast.Env.mutual_inductive_body :=
 {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := 0;
    Ast.Env.ind_npars_rec := 0; Ast.Env.ind_params := [];
    Ast.Env.ind_bodies :=
     [{| Ast.Env.ind_name := "Nat"; Ast.Env.ind_indices := [];
         Ast.Env.ind_sort := Sort.type1; Ast.Env.ind_type := Ast.tSort Sort.type1;
         Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_relevance := Relevant;
         Ast.Env.ind_projs := [];
         Ast.Env.ind_ctors :=
          [{| Ast.Env.cstr_name := "zero"; Ast.Env.cstr_args := [];
              Ast.Env.cstr_indices := []; Ast.Env.cstr_type := Ast.tRel 0;
              Ast.Env.cstr_arity := 0 |};
           {| Ast.Env.cstr_name := "succ";
              Ast.Env.cstr_args :=
               [{| TemplateBasicAst.decl_name := native_field_name "n";
                   TemplateBasicAst.decl_body := None;
                   TemplateBasicAst.decl_type := field |}];
              Ast.Env.cstr_indices := [];
              Ast.Env.cstr_type := Ast.tProd (native_field_name "n") field (Ast.tRel 1);
              Ast.Env.cstr_arity := 1 |}] |}];
    Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition native_field_environment field : Ast.Env.global_env :=
 let env := native_with "native_field_literal" (Ast.tInd native_ind [])
              (Some (native_nat 5)) in
 {| Ast.Env.universes := env.(Ast.Env.universes);
    Ast.Env.retroknowledge := env.(Ast.Env.retroknowledge);
    Ast.Env.declarations := map (fun '(name,decl) =>
      match decl with
      | Ast.Env.InductiveDecl _ => (name,Ast.Env.InductiveDecl (native_field_nat field))
      | _ => (name,decl)
      end) env.(Ast.Env.declarations) |}.
Definition native_identity_lift := native_field_cast (Ast.tSort Sort.type1).
Definition native_twice_identity_lift := Ast.tCast native_identity_lift Cast
 (Ast.tSort Sort.type1).
Definition native_invalid_arity_lift := native_field_cast
 (Ast.tProd (native_field_name "A") (Ast.tSort Sort.type1) (Ast.tSort Sort.type1)).
(** The concretely typed retained-lift constructor has an active registration
    after translation. Raw cast fixtures separately require the real checking
    worker to validate their targets and complete the erased declaration. *)
Example native_checked_lift_has_active_registration :
 template_literal_resolve
  [(PCUICNatRegistrationTests.nr_nat, Ast.Env.InductiveDecl
    (PCUICNatRegistrationBridgeTests.tr_fixture PCUICNatRegistrationTests.nr_nat
      PCUICNatLiteralCheckedFieldTests.ncf_decl))]
  {| requested_nat := Some PCUICNatRegistrationTests.nr_nat; requested_bool := None |}
  LiteralNat = Some PCUICNatRegistrationTests.nr_nat.
Proof. vm_compute;reflexivity. Qed.
Definition native_zero := Ast.tConstruct native_ind 0 [].
Fixpoint native_chain (n : nat) : Ast.term :=
 match n with O => native_zero | S n => Ast.tApp (Ast.tConstruct native_ind 1 []) [native_chain n] end.
Definition native_case (n : N) : Ast.term :=
 Ast.tCase {| ci_ind := native_ind; ci_npar := 0; ci_relevance := Relevant |}
 {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [mkBindAnn nAnon Relevant];
    Ast.preturn := Ast.tInd native_ind []; Ast.pinvert := Some [] |}
 (native_nat n)
 [{| Ast.bcontext := []; Ast.bbody := native_zero |};
  {| Ast.bcontext := [mkBindAnn nAnon Relevant]; Ast.bbody := Ast.tRel 0 |}].
Definition native_fix (n : N) : Ast.term :=
 let na := mkBindAnn nAnon Relevant in
 Ast.tApp (Ast.tFix [{| TemplateBasicAst.dname := na;
   TemplateBasicAst.dtype := Ast.tProd na (Ast.tInd native_ind []) (Ast.tInd native_ind []);
   TemplateBasicAst.dbody := Ast.tLambda na (Ast.tInd native_ind []) (Ast.tRel 0);
   TemplateBasicAst.rarg := 0 |}] 0) [native_nat n].
Definition native_conversion_env (left right : Ast.term) : Ast.Env.global_env :=
 let na := mkBindAnn nAnon Relevant in
 let pty := Ast.tProd na (Ast.tInd native_ind []) (Ast.tSort Sort.type1) in
 let ty := Ast.tProd na pty (Ast.tProd na (Ast.tApp (Ast.tRel 0) [left])
                                     (Ast.tApp (Ast.tRel 1) [right])) in
 let body := Ast.tLambda na pty (Ast.tLambda na (Ast.tApp (Ast.tRel 0) [left]) (Ast.tRel 0)) in
 native_with "native_conversion" ty (Some body).

Definition native_arithmetic_binder := mkBindAnn nAnon Relevant.
Definition native_add_key : kername := (MPfile ["ArithmeticTest"],"Nat.add").
Definition native_add_type :=
 Ast.tProd native_arithmetic_binder (Ast.tInd native_ind [])
  (Ast.tProd native_arithmetic_binder (Ast.tInd native_ind []) (Ast.tInd native_ind [])).
Definition native_add_body :=
 Ast.tFix [{| TemplateBasicAst.dname := native_arithmetic_binder;
  TemplateBasicAst.dtype := native_add_type; TemplateBasicAst.rarg := 1;
  TemplateBasicAst.dbody := Ast.tLambda native_arithmetic_binder (Ast.tInd native_ind [])
   (Ast.tLambda native_arithmetic_binder (Ast.tInd native_ind [])
    (Ast.tCase {| ci_ind := native_ind; ci_npar := 0; ci_relevance := Relevant |}
     {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [native_arithmetic_binder];
        Ast.preturn := Ast.tInd native_ind []; Ast.pinvert := Some [] |}
     (Ast.tRel 0)
     [{| Ast.bcontext := []; Ast.bbody := Ast.tRel 1 |};
      {| Ast.bcontext := [native_arithmetic_binder]; Ast.bbody := Ast.mkApps (Ast.tConstruct native_ind 1 [])
         [Ast.mkApps (Ast.tRel 3) [Ast.tRel 2;Ast.tRel 0]] |}])) |}] 0.
Definition native_false_add_body :=
 Ast.tLambda native_arithmetic_binder (Ast.tInd native_ind [])
  (Ast.tLambda native_arithmetic_binder (Ast.tInd native_ind []) (Ast.tRel 1)).
Definition native_add_call a b := Ast.mkApps (Ast.tConst native_add_key []) [native_nat a;native_nat b].
Definition native_arithmetic_env body lhs rhs : Ast.Env.global_env :=
 let env := native_conversion_env lhs rhs in
 {| Ast.Env.universes := env.(Ast.Env.universes);
    Ast.Env.declarations :=
     match env.(Ast.Env.declarations) with
     | checked :: rest => checked :: (native_add_key,Ast.Env.ConstantDecl
       {| Ast.Env.cst_type := native_add_type; Ast.Env.cst_body := Some body;
          Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant; Ast.Env.cst_quot := None; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |}) :: rest
     | [] => [] end;
    Ast.Env.retroknowledge := env.(Ast.Env.retroknowledge) |}.
Definition native_add_million := native_arithmetic_env native_add_body
 (native_add_call 1000000 1000001) (native_nat 2000001).
Definition native_add_huge := native_arithmetic_env native_add_body
 (native_add_call (N.shiftl 1 4096) (N.succ (N.shiftl 1 4096))) (native_nat (N.succ (N.shiftl 1 4097))).
Definition native_add_wrong_result := native_arithmetic_env native_add_body
 (native_add_call 1000000 17) (native_nat 1000018).
Definition native_add_wrong_body := native_arithmetic_env native_false_add_body
 (native_add_call 17 25) (native_nat 42).
Definition native_add_wrong_body_fallback := native_arithmetic_env native_false_add_body
 (native_add_call 17 25) (native_nat 17).

(** Negative controls: [O] applied to [O], and a type with a free variable. *)
Definition env_ill_typed : Ast.Env.global_env :=
  nat_with "ill_typed" (Ast.tInd nat_ind [])
    (Some (Ast.tApp (Ast.tConstruct nat_ind 0 []) [Ast.tConstruct nat_ind 0 []])).
Definition env_unbound : Ast.Env.global_env := nat_with "unbound" (Ast.tRel 0) None.

(** The executable must retain the PR's recursive-block checks when moving
    from the retired importer to the unified pipeline. *)
Definition env_fix_shape (rarg : nat) : Ast.Env.global_env :=
  let na := mkBindAnn (nNamed "n") Relevant in
  let ty := Ast.tProd na (Ast.tInd nat_ind []) (Ast.tInd nat_ind []) in
  nat_with "fix_shape" ty (Some (Ast.tFix
    [{| TemplateBasicAst.dname := mkBindAnn (nNamed "f") Relevant;
        TemplateBasicAst.dtype := ty;
        TemplateBasicAst.dbody := Ast.tLambda na (Ast.tInd nat_ind []) (Ast.tRel 0);
        TemplateBasicAst.rarg := rarg |}] 0)).

Definition env_cofix_finite : Ast.Env.global_env :=
  nat_with "cofix_finite" (Ast.tInd nat_ind []) (Some (Ast.tCoFix
    [{| TemplateBasicAst.dname := mkBindAnn (nNamed "f") Relevant;
        TemplateBasicAst.dtype := Ast.tInd nat_ind [];
        TemplateBasicAst.dbody := Ast.tConstruct nat_ind 0 [];
        TemplateBasicAst.rarg := 0 |}] 0)).

(** Proof-relevant propositions, checked with [prop_checker_flags]: [and],
    [or], [eq], and an equality over a [Set] with its symmetry,
    transitivity and a use of conversion. *)
Definition and_comm' (A B : Prop) (h : A /\ B) : B /\ A :=
  match h with conj a b => conj b a end.
Definition or_comm' (A B : Prop) (h : A \/ B) : B \/ A :=
  match h with or_introl a => or_intror a | or_intror b => or_introl b end.
Inductive eq_set {A : Set} (x : A) : A -> Prop := eq_set_refl : eq_set x x.
Definition eq_set_sym {A : Set} (x y : A) (e : eq_set x y) : eq_set y x :=
  match e in eq_set _ z return eq_set z x with eq_set_refl => eq_set_refl x end.
Definition eq_set_trans {A : Set} (x y z : A) (e1 : eq_set x y) (e2 : eq_set y z) :
    eq_set x z :=
  match e2 in eq_set _ w return eq_set x w with eq_set_refl => e1 end.
Definition add_0_l_set (n : nat) : eq_set (0 + n) n := eq_set_refl n.
MetaRocq Quote Recursively Definition quoted_logic :=
  (and_comm', or_comm', @eq, @eq_set_sym, @eq_set_trans, add_0_l_set).

(** Transitivity of [Peano.le] by its induction principle, with
    [prop_checker_flags]. *)
Definition le_trans' (n m p : nat) (H1 : n <= m) (H2 : m <= p) : n <= p :=
  le_ind m (fun p => n <= p) H1 (fun p _ IH => le_S n p IH) p H2.
MetaRocq Quote Recursively Definition quoted_le_trans := le_trans'.

(** A match with an inverted case on an [SProp] family indexed over a
    [Set], with [sprop_checker_flags]. *)
Set Definitional UIP.
Inductive seq_set {A : Set} (a : A) : A -> SProp := seq_set_refl : seq_set a a.
Definition inverted_set (n : nat) (e : seq_set 0 n) : nat :=
  match e in seq_set _ m return nat with seq_set_refl => 0 end.
Unset Definitional UIP.
MetaRocq Quote Recursively Definition quoted_inverted_set := inverted_set.

(** A Stdlib arithmetic closure covering equality at irrelevant universe
    instances. Its [f_equal_nat] declaration requires masked comparison of
    [eq]; exact instance comparison rejects this valid closure. *)
MetaRocq Quote Recursively Definition quoted_stdlib_nat :=
  (Peano.le_n_S, Peano.le_S_n, Peano.plus_n_O, PeanoNat.Nat.lt_irrefl,
   PeanoNat.Nat.le_trans).

(** Cumulative template inductives compared at two universe instances.
    The quoter presents a template inductive as a cumulative block with one
    variable per template level, [Irrelevant] when the level only bounds the
    parameter, [Invariant] when it also occurs in a constructor argument. *)

(** [list] at its own level and at [Set]. *)
Definition cumulative_id_list (A : Type) (l : list A) : list A := l.
Definition cumulative_list_nat : list nat := cumulative_id_list nat (@nil nat).
MetaRocq Quote Recursively Definition quoted_cumulative_list := cumulative_list_nat.

(** [eq] at the level of [cumulative_refl] and at [Set]. *)
Definition cumulative_refl (A : Type) (x : A) : x = x := eq_refl.
Definition cumulative_refl_bool : true = true := cumulative_refl bool true.
MetaRocq Quote Recursively Definition quoted_cumulative_eq := cumulative_refl_bool.

(** A two-constructor block (not an eta record) at two unrelated levels
    [cumulative_c] and [cumulative_d] with a common lower level. *)
#[universes(template)] Inductive cumulative_tree (A : Type) : Type :=
| cumulative_leaf : cumulative_tree A
| cumulative_node : A -> cumulative_tree A.
Universe cumulative_c cumulative_d cumulative_e.
Constraint cumulative_e <= cumulative_c.
Constraint cumulative_e <= cumulative_d.
Definition cumulative_at_c (X : Type@{cumulative_c}) (y : cumulative_tree X) : cumulative_tree X := y.
Definition cumulative_at_d (X : Type@{cumulative_d}) (y : cumulative_tree X) : cumulative_tree X := y.
Definition cumulative_c_d (X : Type@{cumulative_e}) (y : cumulative_tree X) : cumulative_tree X :=
  cumulative_at_d X (cumulative_at_c X y).
MetaRocq Quote Recursively Definition quoted_cumulative_block := cumulative_c_d.

(** The same comparison at an [Invariant] block, whose level occurs in a
    constructor argument: the instances [cumulative_c] and [cumulative_d]
    are unrelated, so this is rejected. *)
#[universes(template)] Inductive cumulative_wrap (A : Type) : Type :=
| cumulative_empty : cumulative_wrap A
| cumulative_full : cumulative_tree A -> cumulative_wrap A.
Definition cumulative_wrap_c (X : Type@{cumulative_c}) (y : cumulative_wrap X) : cumulative_wrap X := y.
Definition cumulative_wrap_d (X : Type@{cumulative_d}) (y : cumulative_wrap X) : cumulative_wrap X := y.
Definition cumulative_invariant_c_d (X : Type@{cumulative_e}) (y : cumulative_wrap X) : cumulative_wrap X :=
  cumulative_wrap_d X (cumulative_wrap_c X y).
MetaRocq Quote Recursively Definition quoted_cumulative_invariant := cumulative_invariant_c_d.

(** Bare and under-applied inductive types and constructors, which the
    checker eta-expands over their telescope; they are in constant bodies
    only, so the input is plain ([TemplateKernelViewErase.types_plain]). *)
Inductive box_set (A : Set) : Set := mk_box_set : A -> box_set A.
Definition box_alias := box_set.
Definition mk_box_nat := mk_box_set nat.
Definition succ_alias := S.
MetaRocq Quote Recursively Definition quoted_eta_heads := (box_alias, mk_box_nat, succ_alias).

(** Inputs that are not plain ([TemplateKernelViewErase.types_plain]).
    [unplain_type]: a type with a bare inductive in argument position,
    which the checker eta-expands. [cast_type]: a type that is a cast,
    which the checker removes; both are admissible. [named_block]: [nat]
    whose successor names [nat] instead of the block's variable; the
    checker returns the variable, so the input is not admissible; it is
    accepted with (R1). *)
Definition apply_set (F : Set -> Set) : Set := F nat.
Definition boxed_zero : apply_set box_set := mk_box_set nat 0.
MetaRocq Quote Recursively Definition quoted_unplain_type := boxed_zero.
Definition env_cast_type : Ast.Env.global_env :=
  nat_with "cast_type" (Ast.tCast (Ast.tInd nat_ind []) Cast (Ast.tSort Sort.type0))
    (Some (Ast.tConstruct nat_ind 0 [])).
Definition anon : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition name_successor (c : Ast.Env.constructor_body) : Ast.Env.constructor_body :=
  if Nat.eqb c.(Ast.Env.cstr_arity) 1 then
    {| Ast.Env.cstr_name := c.(Ast.Env.cstr_name);
       Ast.Env.cstr_args := [Ast.Env.vass anon (Ast.tInd nat_ind [])]; Ast.Env.cstr_indices := [];
       Ast.Env.cstr_type := Ast.tProd anon (Ast.tInd nat_ind []) (Ast.tInd nat_ind []);
       Ast.Env.cstr_arity := 1 |}
  else c.
Definition env_named_block : Ast.Env.global_env :=
  let Σ := ExportTests.quoted_nat.1 in
  {| Ast.Env.universes := Σ.(Ast.Env.universes); Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge);
     Ast.Env.declarations := map (fun '(kn, d) => (kn, match d with
       | Ast.Env.InductiveDecl m => Ast.Env.InductiveDecl
           {| Ast.Env.ind_finite := m.(Ast.Env.ind_finite); Ast.Env.ind_npars := m.(Ast.Env.ind_npars); Ast.Env.ind_npars_rec := m.(Ast.Env.ind_npars_rec);
              Ast.Env.ind_params := m.(Ast.Env.ind_params);
              Ast.Env.ind_bodies := map (fun b =>
                {| Ast.Env.ind_name := b.(Ast.Env.ind_name); Ast.Env.ind_indices := b.(Ast.Env.ind_indices);
                   Ast.Env.ind_sort := b.(Ast.Env.ind_sort); Ast.Env.ind_type := b.(Ast.Env.ind_type);
                   Ast.Env.ind_kelim := b.(Ast.Env.ind_kelim);
                   Ast.Env.ind_ctors := map name_successor b.(Ast.Env.ind_ctors);
                   Ast.Env.ind_projs := b.(Ast.Env.ind_projs);
                   Ast.Env.ind_relevance := b.(Ast.Env.ind_relevance) |}) m.(Ast.Env.ind_bodies);
              Ast.Env.ind_universes := m.(Ast.Env.ind_universes);
              Ast.Env.ind_variance := m.(Ast.Env.ind_variance) |}
       | d => d end)) Σ.(Ast.Env.declarations) |}.

(** A synthetic environment over [nat] and [Nat.add], for timing: [c n]
    adds its argument to the results of up to [width] earlier constants,
    through a [let]. *)
Definition add_kn : kername :=
  match ExportTests.quoted_add.2 with Ast.tConst kn _ => kn | _ => nat_kn end.
Definition synth_kn (i : nat) : kername := (MPfile ["Synthetic"], "c" ++ string_of_nat i).
Definition rel_name (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition tnat : Ast.term := Ast.tInd nat_ind [].
Definition tadd (a b : Ast.term) : Ast.term := Ast.tApp (Ast.tConst add_kn []) [a; b].

Definition synth_body (width i : nat) : Ast.term :=
  let calls := map (fun j => Ast.tApp (Ast.tConst (synth_kn (i - S j)) []) [Ast.tRel 0])
    (seq 0 (min width i)) in
  Ast.tLambda (rel_name "x") tnat
    (Ast.tLetIn (rel_name "y") (fold_right tadd (Ast.tRel 0) calls) tnat
      (tadd (Ast.tRel 0) (Ast.tApp (Ast.tConstruct nat_ind 1 []) [Ast.tRel 1]))).

Definition synthetic_env (width n : nat) : Ast.Env.global_env :=
  let Σ := ExportTests.quoted_add.1 in
  let decl i := (synth_kn i, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tProd (rel_name "x") tnat tnat;
       Ast.Env.cst_body := Some (synth_body width i);
       Ast.Env.cst_universes := Monomorphic_ctx; Ast.Env.cst_relevance := Relevant;
         Ast.Env.cst_quot := None ; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |}) in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := List.app (rev_map decl (seq 0 n)) Σ.(Ast.Env.declarations);
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

(** The tests: name, checker flags ([sprop] or [prop], the command-line
    flag of [checker.exe]), expected verdict and environment. *)
Definition sprop : string := "sprop".
Definition prop : string := "prop".
Definition ACCEPT : string := "ACCEPT".
Definition REJECT : string := "REJECT".

Definition test_environments : list (string * string * string * Ast.Env.global_env) :=
  [
   ("native_wrong_sort", sprop, REJECT, nat_with "native_wrong_sort" (Ast.tInd nat_ind [])
      (Some (Ast.tNat nat_ind (NatLit.of_N 0))));
   ("native_field_plain", sprop, ACCEPT, native_field_environment (Ast.tRel 0));
   ("native_field_identity_lift", sprop, ACCEPT, native_field_environment native_identity_lift);
   ("native_field_twice_lift", sprop, ACCEPT, native_field_environment native_twice_identity_lift);
   ("native_field_invalid_arity_lift", sprop, REJECT, native_field_environment native_invalid_arity_lift);
   ("native_add_million", sprop, ACCEPT, native_add_million);
   ("native_add_huge", sprop, ACCEPT, native_add_huge);
   ("native_add_wrong_result", sprop, REJECT, native_add_wrong_result);
   ("native_add_wrong_body", sprop, REJECT, native_add_wrong_body);
   ("native_add_wrong_body_fallback", sprop, ACCEPT, native_add_wrong_body_fallback);
   ("native_large", sprop, ACCEPT, native_with "native_large" (Ast.tInd native_ind [])
      (Some (native_nat (N.shiftl 1 4096))));
   ("native_mixed", sprop, ACCEPT, native_conversion_env (native_nat 5) (native_chain 5));
   ("native_large_equal", sprop, ACCEPT, native_conversion_env
      (native_nat (N.shiftl 1 4096)) (native_nat (N.shiftl 1 4096)));
   ("native_large_unequal", sprop, REJECT, native_conversion_env
      (native_nat (N.shiftl 1 4096)) (native_nat (N.succ (N.shiftl 1 4096))));
   ("native_million_unequal", sprop, REJECT, native_conversion_env
      (native_nat 1000000) (native_nat 1000001));
   ("native_wrong_value", sprop, REJECT, native_conversion_env (native_nat 4) (native_chain 5));
   ("native_case_zero", sprop, ACCEPT, native_conversion_env (native_case 0) (native_nat 0));
   ("native_case_succ", sprop, ACCEPT, native_conversion_env (native_case 1) (native_nat 0));
   ("native_case_wrong", sprop, REJECT, native_conversion_env (native_case 1) (native_nat 1));
   ("native_fix_zero", sprop, ACCEPT, native_conversion_env (native_fix 0) (native_nat 0));
   ("native_fix_succ", sprop, ACCEPT, native_conversion_env (native_fix 5) (native_nat 5));
   ("identity", sprop, ACCEPT, quoted_identity.1);
   ("nat", sprop, ACCEPT, quoted_nat.1);
   ("nat_prop", prop, ACCEPT, quoted_nat.1);
   ("two", sprop, ACCEPT, quoted_two.1);
   ("function_eta", sprop, ACCEPT, quoted_function_eta.1);
   ("record_eta", sprop, ACCEPT, quoted_record_eta.1);
   ("sprop_transport", sprop, ACCEPT, quoted_sprop_transport.1);
   ("positivity_cache", sprop, ACCEPT, quoted_positivity_cache.1);
   ("nested_positivity_cache", sprop, ACCEPT, quoted_nested_positivity_cache.1);
   ("add", sprop, ACCEPT, ExportTests.quoted_add.1);
   ("fix_shape", sprop, ACCEPT, env_fix_shape 0);
   ("fix_bad_rarg", sprop, REJECT, env_fix_shape 1);
   ("cofix_finite", sprop, REJECT, env_cofix_finite);
   (* Template inductives at their default universes; an indexed family *)
   ("list", sprop, ACCEPT, quoted_list.1);
   ("prod", sprop, ACCEPT, quoted_prod.1);
   ("vector", sprop, ACCEPT, ExportTests.quoted_vector.1);
   ("nbox", sprop, ACCEPT, quoted_nbox.1);
   ("point", sprop, ACCEPT, ExportTests.quoted_point.1);
   (* Polymorphic definitions, a cumulative inductive, constraints *)
   ("universes", sprop, ACCEPT, ExportTests.quoted_universes.1);
   ("cofix", sprop, ACCEPT, ExportTests.quoted_cofix.1);
   ("recursive_aliases", prop, ACCEPT, ExportTests.quoted_recursive_aliases.1);
   ("reflexive_transports", prop, ACCEPT, ExportTests.quoted_reflexive_transports.1);
   ("closed_wf", prop, ACCEPT, ExportTests.quoted_closed_wf.1);
   ("closed_prop_choice", prop, ACCEPT, ExportTests.exported_closed_prop_choice.1);
   ("natural_induction", prop, ACCEPT, ExportTests.quoted_natural_induction.1);
   ("positive_induction", prop, ACCEPT, ExportTests.quoted_positive_induction.1);
   ("inverted", sprop, ACCEPT, quoted_inverted_set.1);
   ("logic", prop, ACCEPT, quoted_logic.1);
   ("le_trans", prop, ACCEPT, quoted_le_trans.1);
   ("eta_heads", sprop, ACCEPT, quoted_eta_heads.1);
   (* Not plain: an eta-expanded head and a cast in a type, a named block *)
   ("unplain_type", sprop, ACCEPT, quoted_unplain_type.1);
   ("cast_type", sprop, ACCEPT, env_cast_type);
   ("named_block", sprop, ACCEPT, env_named_block);
   ("synthetic_500", sprop, ACCEPT, synthetic_env 8 500);
   ("synthetic_2000", sprop, ACCEPT, synthetic_env 8 2000);
   (* A mutual block *)
   ("mutual", prop, ACCEPT, ExportTests.quoted_mutual.1);
   (* The other flags: no SProp, respectively no Prop *)
   ("inverted_with_prop", prop, REJECT, quoted_inverted_set.1);
   ("logic_with_sprop", sprop, REJECT, quoted_logic.1);
   (* Stdlib equality across irrelevant universe instances. *)
   ("stdlib_nat", prop, ACCEPT, quoted_stdlib_nat.1);
   (* Cumulative template inductives at two instances *)
   ("cumulative_list", prop, ACCEPT, quoted_cumulative_list.1);
   ("cumulative_eq", prop, ACCEPT, quoted_cumulative_eq.1);
   ("cumulative_block", prop, ACCEPT, quoted_cumulative_block.1);
   ("cumulative_invariant", prop, REJECT, quoted_cumulative_invariant.1);
   (* Malformed environments *)
   ("bad_ill_typed", sprop, REJECT, env_ill_typed);
   ("bad_unbound", sprop, REJECT, env_unbound);
   ("nested_container", prop, ACCEPT, nested_env_positive);
   ("nested_repeated", prop, ACCEPT, nested_env_repeated);
   ("nested_negative", prop, REJECT, nested_env_negative);
   ("nested_ill_typed", prop, REJECT, nested_env_bad_type);
   ("nested_mutual", prop, ACCEPT, nested_env_mutual);
   ("nested_sprop", sprop, ACCEPT, nested_env_sprop_uniform)].

Definition export_tests : list (string * string * string * string) :=
  map (fun '(name, flags, verdict, Σ) => (name, flags, verdict, ExportJsonEnv.print_env Σ))
    (test_environments ++ map (fun '(name, env) =>
      let mode := if existsb (eqb name)
        ["sort_poly_sprop_id"; "sort_poly_sprop_box"; "sort_poly_sprop_record";
         "sort_poly_sprop_copy"; "sort_poly_sprop_mutual"; "sort_poly_sprop_opaque";
         "sort_poly_sprop_have"; "sort_poly_have_ST"; "sort_poly_have_TS"]
        then sprop else prop in
      let verdict := if name == "sort_poly_three_qualities" then REJECT else ACCEPT in
      (name, mode, verdict, env)) SortMonomorphisationTests.quoted_environments ++
      [("sort_poly_three_qualities_sprop", sprop, REJECT,
        SortMonomorphisationTests.quoted_three_qualities.1)]).

Set Extraction Output Directory "extracted".
(* [Driver.streamed_main] (proved equal to [TemplateNestedExportPipeline.run_unified_main]),
   with [Driver.executable_guard_for] on the detected dialect,
   [reprint], [detect_dialect], [Driver.bisect], [Driver.explain],
   [Driver.back_of], [Driver.plain_report] and [Driver.lean_report], are the
   executable's entry points, [export_tests] the test generator's. The
   original main is retained solely for the differential regression
   executable. *)
Separate Extraction DeclarationIndexExtract.indexed_positivity_rank
  LeanTranslate.sk_expr_rec LeanTranslate.r_expr_rec LeanAst.expr_rec_wf LeanAst.decl_wf
  LeanCompactMatcher.match_expr_line
  LeanCompactTable.tbl_find LeanCompactExpr.cs_init LeanCompactExpr.cx_step
  LeanCompactParse.compact_parse
  TemplateStaged.signature_no_variance TemplateStaged.staged_mask_completed
  streamed_main incremental_main incremental_verdict incremental_ln_verdict template_first_translate template_first_translation_program TemplateNestedExportPipeline.run_unified_main executable_template_guard executable_guard_for
  template_first_check
  ImportUnified.reprint ImportUnified.detect_dialect
  bisect explain back_of plain_report lean_report export_tests
  TemplateSyntaxSummary.syntax_summary TemplateSyntaxSummary.summary_check.

From MetaRocq.SafeChecker Require Import TemplateNatLocalBooleanHeadTests.

From MetaRocq.SafeChecker Require Import TemplateNatClosedCertificateTests.

From MetaRocq.SafeChecker Require Import TemplateNativeBytesTests.
