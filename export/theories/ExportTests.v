(* Distributed under the terms of the MIT license. *)
(** * Export format: tests

    Round trips by computation, on hand-written terms covering every
    supported constructor and on environments quoted by the plugin, in the
    [rocq4all] dialect ([ExportJsonEnv]; the format is specified in
    [export/FORMAT.md]).  Terms and environments are compared through
    their printed files: on exportable terms this is Leibniz equality
    ([parse_print_term_file]), resp. [env_equiv] ([env_equiv_dec_spec]),
    and unlike [reflexivity] after [vm_compute] it does not depend on how
    the well-formedness proofs inside universes were computed ([vm_compute]
    gets stuck comparing two Leibniz-equal universe sets built in
    different orders).

    The small examples of each layer, positive and negative, are next to
    the definitions: [ExportJsonTerm.Examples] (every record kind, the
    memoized names and levels, the sort shift, the application invariant,
    leniency, sparse ids; refused: forward reference, duplicate id, id 0
    for a name, [imax] in a sort, two tags, an unknown top-level key, a
    Lean declaration) and [ExportJsonEnv.Examples] (the meta line, the
    header; refused: no dialect, dialect version 1, no meta line, header
    out of order or twice, no [retro], a Lean declaration, unresolved
    references).  This file adds the quoted environments and mutations of
    their printed files. *)
From MetaRocq.Utils Require Import utils bytestring MRMaxCase.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.Export Require Import ExportJsonEnv.
From MetaRocq.Export Require RecursiveAliasExamples ReflexiveTransportExamples.
From Corelib Require Import PrimFloat PrimInt63.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Definition term_roundtrip (t : term) : bool :=
  exportable t &&
  match parse_term_file (print_term_file t) with
  | Some t' => String.eqb (print_term_file t') (print_term_file t)
  | None => false
  end.

Definition env_roundtrip (Σ : global_env) : bool :=
  exportable_env Σ &&
  match parse_env (print_env Σ) with
  | Some Σ' => env_equiv_dec Σ Σ'
  | None => false
  end.

(** A file from its lines. *)
Definition file (ls : list string) : string :=
  fold_right (fun l acc => String.append l (String.String Byte.x0a acc)) String.EmptyString ls.

(** ** Terms *)

Definition kn_nat : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
Definition ind_nat := {| inductive_mind := kn_nat; inductive_ind := 0 |}.
Definition tnat := tInd ind_nat [].
Definition na (s : ident) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition anon : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.

Definition lvl (s : string) := Universe.of_level (Level.level s).
Definition u_algebraic : Universe.t :=
  Universe.add_list [(Level.lvar 0, 1); (Level.lzero, 0)] (Universe.make (Level.level "a", 2)).

Definition every_constructor : term :=
  tLetIn (na "x") (tCast (tRel 0) VmCast (tSort (Sort.sType u_algebraic)))
    (tSort Sort.sProp)
    (tApp (tConst (MPdot (MPbound ["M"] "X" 3) "N", "c") [lvl "a"; u_algebraic])
       [tProd anon (tSort Sort.sSProp) (tRel 0);
        tConstruct ind_nat 1 [];
        tCast (tRel 2) NativeCast (tRel 3);
        tCast (tRel 2) Cast (tRel 3);
        tProj {| proj_ind := ind_nat; proj_npars := 0; proj_arg := 1 |} (tRel 4);
        tCase {| ci_ind := ind_nat; ci_npar := 0; ci_relevance := Irrelevant |}
          {| puinst := [lvl "b"]; pparams := [tRel 1; tnat]; pcontext := [na "n"; anon];
             preturn := tnat; pinvert := Some [tRel 1; tRel 2] |}
          (tRel 0)
          [{| bcontext := []; bbody := tRel 0 |}; {| bcontext := [na "m"]; bbody := tRel 1 |}];
        tCase {| ci_ind := ind_nat; ci_npar := 0; ci_relevance := Relevant |}
          {| puinst := []; pparams := []; pcontext := [anon]; preturn := tnat; pinvert := None |}
          (tRel 0) [];
        tFix [{| dname := na "f"; dtype := tProd anon tnat tnat;
                 dbody := tLambda (na "n") tnat (tApp (tRel 1) [tRel 0]); rarg := 0 |};
              {| dname := na "g"; dtype := tnat; dbody := tRel 0; rarg := 7 |}] 1;
        tCoFix [{| dname := anon; dtype := tnat; dbody := tRel 0; rarg := 0 |}] 0;
        tLambda (na "") tnat (tRel 0)]).

Example every_constructor_roundtrip : term_roundtrip every_constructor = true.
Proof. vm_compute. reflexivity. Qed.

Example native_float_roundtrips :
  forallb (fun f => term_roundtrip (tFloat f))
    [zero; neg_zero; infinity; neg_infinity; nan; opp one; next_up zero] = true.
Proof. vm_compute. reflexivity. Qed.

Example native_float_zero_sign :
  print_term_file (tFloat zero) <> print_term_file (tFloat neg_zero).
Proof. vm_compute. discriminate. Qed.

Example malformed_float_rejected :
  parse_term_file (file
    ["{""floatLit"":{""finite"":{""exponent"":1024,""mantissa"":1,""negative"":false}},""ie"":0}"])
  = None.
Proof. vm_compute. reflexivity. Qed.

Example uint63_literal_roundtrips :
  forallb (fun i => term_roundtrip (tInt i)) [0%uint63; 9223372036854775807%uint63] = true.
Proof. vm_compute. reflexivity. Qed.

Example primitive_string_literal_roundtrips :
  term_roundtrip (tString (PrimString.make 0%uint63 0%uint63)) &&
  term_roundtrip (tString (PrimString.cat (PrimString.make 1%uint63 0%uint63)
    (PrimString.make 1%uint63 255%uint63))) = true.
Proof. vm_compute. reflexivity. Qed.

Example native_literal_out_of_range :
  (parse_term_file (file ["{""ie"":0,""uint63Lit"":9223372036854775808}"]),
   parse_term_file (file ["{""ie"":0,""primStringLit"":[256]}"])) = (None, None).
Proof. vm_compute. reflexivity. Qed.

(** Identifiers are JSON strings: spaces, newlines, quotes, backslashes,
    control bytes, digits and the empty string are fine. *)
Example odd_names_roundtrip :
  term_roundtrip (tLambda (na ("a b:
3 ""\" ++ String.String Byte.x01 String.EmptyString))
                   (tConst (MPfile [""; "12"], " ") []) (tRel 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Unsupported constructors are printed by the total printer but not
    parsed, and refused by the checked printer. *)
Example var_not_parsed : parse_term_file (print_term_file (tApp (tVar "x") [tRel 0])) = None.
Proof. vm_compute. reflexivity. Qed.
Example var_not_printed : print_term_file_checked (tApp (tVar "x") [tRel 0]) = None.
Proof. vm_compute. reflexivity. Qed.

(** A huge id is looked up, not allocated. *)
Example huge_id_not_parsed :
  parse_term_file (file ["{""app"":{""arg"":99999999999999999999,""fn"":99999999999999999999},""ie"":0}"]) = None.
Proof. vm_compute. reflexivity. Qed.

(** A file cut in the middle of a line is refused; a file cut at a line
    boundary is a smaller term (the root is the last [ie] line). *)
Example truncated_not_parsed :
  parse_term_file (String.substring 0 20 (print_term_file every_constructor)) = None.
Proof. vm_compute. reflexivity. Qed.

Example hand_written_parsed : parse_term_file (file ["{""bvar"":7,""ie"":0}"]) = Some (tRel 7).
Proof. vm_compute. reflexivity. Qed.

Example hand_written_app :
  parse_term_file (file ["{""bvar"":7,""ie"":0}"; "{""ie"":1,""prop"":null}";
                         "{""in"":1,""str"":{""pre"":0,""str"":""M""}}";
                         "{""in"":2,""num"":{""i"":0,""pre"":1}}";
                         "{""in"":3,""str"":{""pre"":2,""str"":""x""}}";
                         "{""const"":{""name"":3,""us"":[]},""ie"":2}";
                         "{""app"":{""arg"":1,""fn"":0},""ie"":3}";
                         "{""app"":{""arg"":2,""fn"":3},""ie"":4}"]) =
  Some (tApp (tRel 7) [tSort Sort.sProp; tConst (MPfile ["M"], "x") []]).
Proof. vm_compute. reflexivity. Qed.

(** Ids must increase. *)
Example decreasing_id_not_parsed :
  parse_term_file (file ["{""bvar"":0,""ie"":1}"; "{""bvar"":0,""ie"":0}"]) = None.
Proof. vm_compute. reflexivity. Qed.

(** A DAG: line 0 is shared three times; the verified printer never
    shares expressions, but the parser accepts it. *)
Example dag_parsed :
  parse_term_file (file ["{""bvar"":7,""ie"":0}"; "{""ie"":1,""prop"":null}";
                         "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":0,""type"":0},""ie"":2}";
                         "{""app"":{""arg"":0,""fn"":2},""ie"":3}";
                         "{""app"":{""arg"":1,""fn"":3},""ie"":4}"]) =
  Some (tApp (tProd {| binder_name := nAnon; binder_relevance := Relevant |} (tRel 7) (tRel 7))
          [tRel 7; tSort Sort.sProp]).
Proof. vm_compute. reflexivity. Qed.

(** Prop-only positive induction, including the compatible quoted Stdlib name. *)
Module PositiveInductionFixture.
  Local Unset Elimination Schemes.
  Inductive Reachable : positive -> Prop :=
  | one : Reachable xH
  | next : forall p, Reachable p -> Reachable (Pos.succ p).
  Definition all_positive : forall p, Reachable p :=
    Pos.peano_ind Reachable one next.
End PositiveInductionFixture.

MetaRocq Quote Recursively Definition quoted_positive_induction :=
  PositiveInductionFixture.all_positive.

(** ** Hand-written environments *)

Definition meta_line := "{""meta"":{""format"":{""dialect"":{""name"":""rocq4all"",""version"":""2""},""version"":""3.1.0""}}}".

Definition hand_written_env : string :=
  file [meta_line; "{""univs"":{""cstrs"":[],""levels"":[]}}";
        "{""retro"":{""array"":null,""eq"":null,""float"":null,""int"":null,""quot"":null,""quotMk"":null,""string"":null}}";
        "{""ie"":0,""prop"":null}";
        "{""in"":1,""str"":{""pre"":0,""str"":""M""}}"; "{""in"":2,""num"":{""i"":0,""pre"":1}}";
        "{""in"":3,""str"":{""pre"":2,""str"":""x""}}";
        "{""rconst"":{""body"":null,""name"":3,""type"":0,""univs"":""mono""}}"].

Example hand_written_env_parsed :
  match parse_env hand_written_env with
  | Some Σ => (List.length (declarations Σ) =? 1) && env_roundtrip Σ
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Quoted environments *)

MetaRocq Quote Recursively Definition quoted_recursive_aliases := RecursiveAliasExamples.use_aliases.
MetaRocq Quote Recursively Definition quoted_nat := nat.
MetaRocq Quote Recursively Definition quoted_add := Nat.add.
MetaRocq Quote Recursively Definition quoted_vector := Vector.t.
MetaRocq Quote Recursively Definition quoted_le_n_S := PeanoNat.Nat.le_trans.

Set Primitive Projections.
Record point := { px : nat ; py : nat }.
Unset Primitive Projections.
MetaRocq Quote Recursively Definition quoted_point := (fun p : point => px p + py p).

Polymorphic Definition universe_identity@{u} (A : Type@{u}) (x : A) := x.
Polymorphic Cumulative Inductive universe_box@{u v} (A : Type@{u}) : Type@{max(u,v)} :=
| make_universe_box : A -> universe_box A.
Polymorphic Definition box_use@{u v w | u < w, v <= w} (A : Type@{u}) (x : A) : universe_box@{u v} A :=
  make_universe_box A x.
MetaRocq Quote Recursively Definition quoted_universes := (box_use, universe_identity).

Inductive even : nat -> Prop :=
| even_O : even 0
| even_S n : odd n -> even (S n)
with odd : nat -> Prop :=
| odd_S n : even n -> odd (S n).
MetaRocq Quote Recursively Definition quoted_mutual := even.

CoInductive stream := Cons { hd : nat; tl : stream }.
CoFixpoint zeros : stream := Cons 0 zeros.
Definition cast_zeros := (zeros : stream) <: stream.
MetaRocq Quote Recursively Definition quoted_cofix := cast_zeros.

(** Normalize equality transport while retaining nonreflexive proofs and
    leaving data-valued/partial applications unchanged. *)
MetaRocq Quote Recursively Definition quoted_reflexive_transports :=
  ReflexiveTransportExamples.use_transports.
MetaRocq Quote Definition quoted_prop_identity := (fun (P : Prop) (p : P) => p).
MetaRocq Quote Definition quoted_transport_inline :=
  (fun (P : Prop) (p : P) => @eq_rect Prop P (fun X : Prop => X) p P (@eq_refl Prop P)).
MetaRocq Quote Definition quoted_transport_local :=
  (fun (P : Prop) (p : P) => let e := @eq_refl Prop P in
    @eq_rect Prop P (fun X : Prop => X) p P e).
Example reflexive_transport_inline : quoted_transport_inline = quoted_prop_identity.
Proof. reflexivity. Qed.
Example reflexive_transport_local : quoted_transport_local = quoted_prop_identity.
Proof. reflexivity. Qed.
MetaRocq Quote Definition quoted_rect_head := @eq_rect.
MetaRocq Quote Definition quoted_unknown_transport :=
  (fun (P Q : Prop) (p : P) (h : P = Q) => @eq_rect Prop P (fun X : Prop => X) p Q h).
MetaRocq Quote Definition quoted_opaque_transport :=
  (fun (P : Prop) (p : P) => @eq_rect Prop P (fun X : Prop => X) p P
    (ReflexiveTransportExamples.Stuck.hidden_equality P)).
MetaRocq Quote Definition quoted_partial_transport := (fun (A : Type) (x : A) => @eq_rect A x).
Fixpoint quoted_application_head (t : term) : term :=
  match t with
  | tLambda _ _ body => quoted_application_head body
  | tApp head _ => head
  | _ => t
  end.
Definition has_rect_head (t : term) : bool :=
  match quoted_application_head t, quoted_rect_head with
  | tConst kn _, tConst rect _ => Kername.eqb kn rect
  | _, _ => false
  end.
Fixpoint quoted_body (t : term) : term :=
  match t with tLambda _ _ b => quoted_body b | _ => t end.
Fixpoint transport_scrutinee (t : Ast.term) : option Ast.term :=
  match t with
  | tLambda _ _ b => transport_scrutinee b
  | tCase _ _ proof _ => Some proof
  | _ => None
  end.
MetaRocq Quote Definition quoted_opaque_proof :=
  (fun (P : Prop) (p : P) => ReflexiveTransportExamples.Stuck.hidden_equality P).
Example propositional_transport_keeps_proofs :
  transport_scrutinee quoted_unknown_transport = Some (tRel 0) /\
  transport_scrutinee quoted_opaque_transport = Some (quoted_body quoted_opaque_proof).
Proof. split; reflexivity. Qed.
Example partial_transport_preserved :
  has_rect_head quoted_partial_transport = true.
Proof. vm_compute. reflexivity. Qed.
MetaRocq Quote Definition quoted_transport_contexts :=
  (fun (h : O = O) (n : nat) =>
    Nat.add (let e := @eq_refl nat O in @eq_rect nat O (fun _ => nat) n O e)
            (let e := h in @eq_rect nat O (fun _ => nat) n O e)).
Example transport_reduction_respects_context :
  match quoted_transport_contexts with
  | tLambda _ _ (tLambda _ _ (tApp _ [tRel 0; tLetIn _ _ _ retained])) =>
      has_rect_head retained
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.
MetaRocq Quote Definition quoted_transport_used_let :=
  (fun n : nat => let x := S n in @eq_rect nat O (fun _ => nat) x O (@eq_refl nat O)).
MetaRocq Quote Definition quoted_used_let := (fun n : nat => let x := S n in x).
Example transport_reduction_keeps_used_binding :
  quoted_transport_used_let = quoted_used_let.
Proof. reflexivity. Qed.
Example reflexive_transports_roundtrip : env_roundtrip (fst quoted_reflexive_transports) = true.
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Definition quoted_wf_head := @well_founded_induction_type.
MetaRocq Quote Definition quoted_prop_wf :=
  (fun (A : Type) (R : A -> A -> Prop) (wf : well_founded R)
    (P : A -> Prop) (step : forall x, (forall y, R y x -> P y) -> P x) =>
      @well_founded_induction_type A R wf P step).
Example propositional_wf_exposes_recursion :
  match quoted_application_head quoted_prop_wf with
  | tFix _ _ => true | _ => false end = true.
Proof. reflexivity. Qed.
MetaRocq Quote Definition quoted_data_wf :=
  (fun (A : Type) (R : A -> A -> Prop) (wf : well_founded R)
    (P : A -> Type) (step : forall x, (forall y, R y x -> P y) -> P x) (x : A) =>
      @well_founded_induction_type A R wf P step x).
MetaRocq Quote Definition quoted_partial_wf :=
  (fun (A : Type) (R : A -> A -> Prop) (wf : well_founded R) =>
      @well_founded_induction_type A R wf).
Definition has_wf_head (t : term) : bool :=
  match quoted_application_head t, quoted_wf_head with
  | tConst kn _, tConst wf _ => Kername.eqb kn wf | _, _ => false end.
Example data_and_unspecialized_wf_preserved :
  has_wf_head quoted_data_wf && has_wf_head quoted_partial_wf = true.
Proof. vm_compute. reflexivity. Qed.
MetaRocq Quote Recursively Definition quoted_closed_wf :=
  ReflexiveTransportExamples.closed_wf_induction.

MetaRocq Quote Definition quoted_closed_prop_choice :=
  ReflexiveTransportExamples.closed_prop_choice.
MetaRocq Quote Recursively Definition exported_closed_prop_choice :=
  ReflexiveTransportExamples.closed_prop_choice.
MetaRocq Quote Definition quoted_helper_head := @ReflexiveTransportExamples.Helper.choose.
MetaRocq Quote Definition quoted_data_helper :=
  (fun (P : bool -> Type) pt pf b => @ReflexiveTransportExamples.Helper.choose P pt pf b).
MetaRocq Quote Definition quoted_hidden_helper_head := @ReflexiveTransportExamples.Helper.hidden_choose.
MetaRocq Quote Definition quoted_hidden_helper :=
  (fun b => @ReflexiveTransportExamples.Helper.hidden_choose (fun _ => True) I I b).
Example data_and_opaque_helpers_preserved :
  (match quoted_application_head quoted_data_helper, quoted_helper_head with
   | tConst a _, tConst b _ => Kername.eqb a b | _, _ => false end) &&
  (match quoted_application_head quoted_hidden_helper, quoted_hidden_helper_head with
   | tConst a _, tConst b _ => Kername.eqb a b | _, _ => false end) = true.
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Recursively Definition quoted_helper_levels :=
  ReflexiveTransportExamples.LevelFootprint.use_hidden_level.
MetaRocq Quote Definition quoted_unfolded_helper :=
  @ReflexiveTransportExamples.Helper.choose_with_level.
Example specialized_helper_declaration_is_absent :
  match quoted_unfolded_helper with
  | tConst kn _ =>
    find (fun kd => Kername.eqb (fst kd) kn)
      (fst quoted_helper_levels).(Ast.Env.declarations) = None
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
MetaRocq Quote Definition quoted_hidden_sort :=
  Type@{ReflexiveTransportExamples.Helper.hidden_level}.
Example unfolded_helper_levels_are_declared :
  match quoted_hidden_sort with
  | tSort (Universes.Sort.sType u) =>
    LevelExprSet.for_all (fun l =>
      LevelSet.mem (LevelExpr.get_level l)
        (fst quoted_helper_levels).(Ast.Env.universes).1) u
  | _ => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Module MaxCaseFixture.
Definition proof (n m : positive) (P : positive -> Prop)
  (left : (m <= n)%positive -> P n) (right : (n <= m)%positive -> P m) :=
  Pos.max_case_strong n m P left right.
End MaxCaseFixture.
MetaRocq Quote Recursively Definition quoted_max_case := MaxCaseFixture.proof.
MetaRocq Quote Definition quoted_max_case_target := positive_max_case_strong.
MetaRocq Quote Definition quoted_max_case_application :=
  (fun n m (P : positive -> Prop) left right => Pos.max_case_strong n m P left right).
MetaRocq Quote Definition quoted_max_case_partial :=
  (fun n m (P : positive -> Prop) => Pos.max_case_strong n m P).
Example max_case_proof_applications_reconstructed :
  quoted_application_head quoted_max_case_application = quoted_max_case_target /\
  quoted_application_head quoted_max_case_partial = quoted_max_case_target.
Proof. split; reflexivity. Qed.
MetaRocq Quote Definition quoted_max_case_source := Pos.max_case_strong.
MetaRocq Quote Definition quoted_max_case_data :=
  (fun n m (P : positive -> Type) left right => Pos.max_case_strong n m P left right).
MetaRocq Quote Definition quoted_max_case_unspecialized :=
  (fun n m => Pos.max_case_strong n m).
Example max_case_data_and_unspecialized_preserved :
  quoted_application_head quoted_max_case_data = quoted_max_case_source /\
  quoted_application_head quoted_max_case_unspecialized = quoted_max_case_source.
Proof. split; reflexivity. Qed.
MetaRocq Quote Definition quoted_max_case_overapplied :=
  (fun n m => Pos.max_case_strong n m (fun _ => forall _ : unit, True)
    (fun _ _ => I) (fun _ _ => I) tt).
Example max_case_extra_arguments_preserved :
  quoted_application_head quoted_max_case_overapplied = quoted_max_case_target /\
  (match quoted_body quoted_max_case_overapplied with
   | tApp _ args => List.length args | _ => 0 end) = 6.
Proof. split; reflexivity. Qed.
Example max_case_replacement_has_body :
  (match quoted_max_case_target with
   | tConst kn _ =>
     match find (fun kd => Kername.eqb (fst kd) kn)
       (fst quoted_max_case).(Ast.Env.declarations) with
     | Some (_, Ast.Env.ConstantDecl cb) =>
       match cb.(Ast.Env.cst_body) with Some _ => true | None => false end
     | _ => false end
   | _ => false end) = true.
Proof. vm_compute. reflexivity. Qed.
Example max_case_roundtrip : env_roundtrip (fst quoted_max_case) = true.
Proof. vm_compute. reflexivity. Qed.

Set Definitional UIP.
Inductive seq {A : Type} (a : A) : A -> SProp := srefl : seq a a.
Definition inverted (n : nat) (e : seq 0 n) : nat := match e in seq _ m return nat with srefl => 0 end.
MetaRocq Quote Recursively Definition quoted_inverted := inverted.

(** The exported standard-library name keeps its statement and points to
    the checked Prop-only proof, whose definition is included in the closure. *)
MetaRocq Quote Recursively Definition quoted_integer_induction := Z.strong_right_induction.
MetaRocq Quote Definition quoted_integer_induction_proof := integer_strong_right_induction.

Example quoted_integer_induction_body :
  (match snd quoted_integer_induction with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_integer_induction).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) => cb.(Ast.Env.cst_body)
       | _ => None
       end
   | _ => None
   end) = Some quoted_integer_induction_proof.
Proof. vm_compute. reflexivity. Qed.

Example quoted_integer_induction_proof_present :
  (match quoted_integer_induction_proof with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_integer_induction).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) =>
           match cb.(Ast.Env.cst_body) with Some _ => true | None => false end
       | _ => false
       end
   | _ => false
   end) = true.
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Recursively Definition quoted_propositional_transports :=
  ReflexiveTransportExamples.Propositional.use_propositional_transports.
Example propositional_transports_roundtrip :
  env_roundtrip (fst quoted_propositional_transports) = true.
Proof. vm_compute. reflexivity. Qed.

Module NaturalInductionFixture.
  Local Unset Elimination Schemes.
  Inductive Reachable : N -> Prop :=
  | zero : Reachable N0
  | next : forall n, Reachable n -> Reachable (N.succ n).
  Definition all_naturals := N.peano_ind Reachable zero next.
End NaturalInductionFixture.
MetaRocq Quote Recursively Definition quoted_natural_induction :=
  NaturalInductionFixture.all_naturals.
Example quoted_natural_induction_roundtrip :
  env_roundtrip (fst quoted_natural_induction) = true.
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Recursively Definition quoted_natural_peano := N.peano_ind.
MetaRocq Quote Definition quoted_natural_peano_proof := natural_peano_ind.
Example quoted_natural_peano_body :
  (match snd quoted_natural_peano with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_natural_peano).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) => cb.(Ast.Env.cst_body)
       | _ => None
       end
   | _ => None
   end) = Some quoted_natural_peano_proof.
Proof. vm_compute. reflexivity. Qed.
Example quoted_natural_peano_proof_present :
  (match quoted_natural_peano_proof with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_natural_peano).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) =>
           match cb.(Ast.Env.cst_body) with Some _ => true | None => false end
       | _ => false
       end
   | _ => false
   end) = true.
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Recursively Definition quoted_natural_bi := N.bi_induction.
MetaRocq Quote Definition quoted_natural_bi_proof := natural_bi_induction.
Example quoted_natural_bi_body :
  (match snd quoted_natural_bi with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_natural_bi).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) => cb.(Ast.Env.cst_body)
       | _ => None
       end
   | _ => None
   end) = Some quoted_natural_bi_proof.
Proof. vm_compute. reflexivity. Qed.
Example quoted_natural_bi_proof_present :
  (match quoted_natural_bi_proof with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_natural_bi).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) =>
           match cb.(Ast.Env.cst_body) with Some _ => true | None => false end
       | _ => false
       end
   | _ => false
   end) = true.
Proof. vm_compute. reflexivity. Qed.

MetaRocq Quote Recursively Definition quoted_natural_strong := N.strong_right_induction.
MetaRocq Quote Definition quoted_natural_strong_proof := natural_strong_right_induction.
Example quoted_natural_strong_body :
  (match snd quoted_natural_strong with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_natural_strong).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) => cb.(Ast.Env.cst_body)
       | _ => None
       end
   | _ => None
   end) = Some quoted_natural_strong_proof.
Proof. vm_compute. reflexivity. Qed.
Example quoted_natural_strong_proof_present :
  (match quoted_natural_strong_proof with
   | tConst kn _ =>
       match find (fun kd => Kername.eqb (fst kd) kn)
         (fst quoted_natural_strong).(Ast.Env.declarations) with
       | Some (_, Ast.Env.ConstantDecl cb) =>
           match cb.(Ast.Env.cst_body) with Some _ => true | None => false end
       | _ => false
       end
   | _ => false
   end) = true.
Proof. vm_compute. reflexivity. Qed.

Example quoted_positive_induction_roundtrip : env_roundtrip (fst quoted_positive_induction) = true.
Proof. vm_compute. reflexivity. Qed.

Example quoted_recursive_aliases_roundtrip : env_roundtrip (fst quoted_recursive_aliases) = true.
Proof. vm_compute. reflexivity. Qed.

Example quoted_nat_roundtrip : env_roundtrip (fst quoted_nat) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_add_roundtrip : env_roundtrip (fst quoted_add) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_vector_roundtrip : env_roundtrip (fst quoted_vector) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_le_n_S_roundtrip : env_roundtrip (fst quoted_le_n_S) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_point_roundtrip : env_roundtrip (fst quoted_point) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_universes_roundtrip : env_roundtrip (fst quoted_universes) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_mutual_roundtrip : env_roundtrip (fst quoted_mutual) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_cofix_roundtrip : env_roundtrip (fst quoted_cofix) = true.
Proof. vm_compute. reflexivity. Qed.
Example quoted_inverted_roundtrip : env_roundtrip (fst quoted_inverted) = true.
Proof. vm_compute. reflexivity. Qed.

(** The quoted terms themselves. *)
Example quoted_terms_roundtrip :
  forallb term_roundtrip [snd quoted_nat; snd quoted_add; snd quoted_point; snd quoted_universes;
                          snd quoted_cofix; snd quoted_inverted] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Mutations of a printed environment *)

(** The lines of [print_env (fst quoted_add)] (two declarations, [nat]
    and [Nat.add]) after the meta line. *)
Definition add_lines : list json := print_env_lines (fst quoted_add).

Definition with_meta (m : list (string * json)) (ls : list json) : string :=
  print_lines (jenc_meta m :: ls).

Definition ndecls (s : string) : option nat :=
  option_map (fun Σ => List.length (declarations Σ)) (parse_env s).

Definition is_decl_line (j : json) : bool :=
  match j with JObj [("rconst", _)] | JObj [("rinductive", _)] => true | _ => false end.

(** The lines up to and including the [k]-th declaration line. *)
Fixpoint upto_decl (k : nat) (ls : list json) : list json :=
  match ls with
  | [] => []
  | j :: ls => j :: (if is_decl_line j then match k with 0 => [] | S k => upto_decl k ls end
                     else upto_decl k ls)
  end.

(** The meta line without [format.dialect] (a Lean meta line), with
    another dialect name or version, or with the dialect not an object. *)
Definition meta_with_format (fmt : list (string * json)) : list (string * json) :=
  [("exporter", JObj [("name", JStr "rocq4all-export"); ("version", JStr "1.0.0")]);
   ("format", JObj fmt)].

Definition dialect (n v : string) : json := JObj [("name", JStr n); ("version", JStr v)].

Example mutated_meta :
  map (fun m => ndecls (with_meta m add_lines))
    [rocq_meta;
     meta_with_format [("dialect", dialect "rocq4all" "2"); ("version", JStr "3.1.0")];
     (* other members are not read: no [format.version], unknown members *)
     [("format", JObj [("dialect", dialect "rocq4all" "2")]); ("x", JNull)];
     meta_with_format [("version", JStr "3.1.0")];
     meta_with_format [("dialect", dialect "rocq4all" "1"); ("version", JStr "3.1.0")];
     meta_with_format [("dialect", dialect "lean" "1"); ("version", JStr "3.1.0")];
     meta_with_format [("dialect", JStr "rocq4all"); ("version", JStr "3.1.0")];
     [("exporter", JNull)]] =
  [Some 2; Some 2; Some 2; None; None; None; None; None].
Proof. vm_compute. reflexivity. Qed.

(** Cut at a line boundary after the header, the file is a valid
    environment with fewer declarations; cut in the middle of a line, or
    with a second meta line or a Lean declaration appended, it is not. *)
Definition add_file : string := print_env (fst quoted_add).

Example truncations :
  (ndecls add_file,
   ndecls (with_meta rocq_meta (upto_decl 0 add_lines)),
   ndecls (String.substring 0 (String.length add_file - 3) add_file),
   ndecls (String.substring 0 (String.length add_file / 2) add_file),
   ndecls (print_lines (jenc_meta rocq_meta :: jenc_meta rocq_meta :: add_lines)),
   ndecls (String.append add_file (file ["{""def"":{""name"":1}}"]))) =
  (Some 2, Some 1, None, None, None, None).
Proof. vm_compute. reflexivity. Qed.

(** What a file looks like. *)
Definition example_file := Eval vm_compute in print_env (fst quoted_nat).

(** Scheduling hints survive the optional wire field. Older files omit it and
    decode to zero; nonzero hints must round-trip unchanged. *)
Definition height_example : Env.global_env :=
  {| Env.universes := ContextSet.empty; Env.retroknowledge := Env.retroknowledge Env.empty_global_env;
     Env.declarations := [((MPfile [], "height_example"), Env.ConstantDecl
       {| Env.cst_type := tSort Sort.type1; Env.cst_body := Some (tSort Sort.type0);
          Env.cst_universes := Monomorphic_ctx; Env.cst_relevance := Relevant;
          Env.cst_quot := None; Env.cst_height := 7; Env.cst_abbrev := false; Env.cst_opaque := false  |})] |}.
Example nonzero_height_roundtrip : env_roundtrip height_example = true.
Proof. vm_compute. reflexivity. Qed.
