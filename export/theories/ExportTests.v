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
    header; refused: no dialect, dialect version 2, no meta line, header
    out of order or twice, no [retro], a Lean declaration, unresolved
    references).  This file adds the quoted environments and mutations of
    their printed files. *)
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Template Require Import Loader Ast.
From MetaRocq.Export Require Import ExportJsonEnv.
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

(** ** Hand-written environments *)

Definition meta_line := "{""meta"":{""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""}}}".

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

Set Definitional UIP.
Inductive seq {A : Type} (a : A) : A -> SProp := srefl : seq a a.
Definition inverted (n : nat) (e : seq 0 n) : nat := match e in seq _ m return nat with srefl => 0 end.
MetaRocq Quote Recursively Definition quoted_inverted := inverted.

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
     meta_with_format [("dialect", dialect "rocq4all" "1"); ("version", JStr "3.1.0")];
     (* other members are not read: no [format.version], unknown members *)
     [("format", JObj [("dialect", dialect "rocq4all" "1")]); ("x", JNull)];
     meta_with_format [("version", JStr "3.1.0")];
     meta_with_format [("dialect", dialect "rocq4all" "2"); ("version", JStr "3.1.0")];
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
