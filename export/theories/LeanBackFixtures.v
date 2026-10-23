(* Distributed under the terms of the MIT license. *)
(** * Lean back-translation: the round trip on small checked fixtures

    The outputs of [pipeline/checker.exe] on small Lean exports it
    accepts, copied as lists of lines (a quote doubled), with the exports
    themselves where the round trip is compared here: the accepted
    crafted exports of [pipeline/fixtures/lean/crafted] ([NAME_out],
    [NAME_lean]; [12_universes] is [universes12]), except the big ones
    ([natVal_3000], [record_dep_proj]), which, like [DirectImport],
    [QuotNoSound] and [AppliedProjection], are validated end to end by
    [pipeline/run_tests.sh] (every Lean export the checker accepts is
    validated, and its [--back] file is a fixpoint).  [recursors] and
    [quot_primitives] (outputs only) carry the recursors of the three
    body forms and the quotient primitives for the mutations below.

    - The round trip ([roundtrip_ok], [back_lean] against [norm_lean],
      which is [validate_d lean_spec]) holds on every embedded export,
      including [imax_mask], where [c.{u,v} : Sort (imax u v)] is checked
      at mask 2 as [c : SProp].  The normal form of an export is a
      fixpoint of [canon_x] and [resolve] reads [lfile_of] of it back.
    - On [ctor_param_conv], the readings of the block and of its
      recursor are exactly the declarations of the export ([resolve]), up
      to the binder names of the constructor's parameters (the
      translation takes them from the arity, [rename]); the constructor's
      own parameter types come back from its certificate.
    - Every declaration of [recursors] and [quot_primitives] reads back
      ([back_x_explain]).
    - Near misses, mutations of these environments: a recursor without
      its fixpoint, with a branch of another arity, with permuted
      projections or other fields; a [Quot.lift] with the body of
      [Quot.ind], a certificate naming another primitive, a [Quot] block
      without its certificate, a certificate without its primitive; a
      constructor certificate of another type; at a mask, the type that a
      specialisation of the mask-0 normal form would give; another
      export, a missing declaration, another body.

    Regeneration, from [pipeline] after [make -C pipeline] (GNU sed,
    [\x22] is a double quote; a [NAME_lean] list is the export itself):
<<
      ulimit -s unlimited
      ./checker.exe fixtures/lean/crafted/NAME.ndjson OUT.ndjson
      sed 's/\x22/\x22\x22/g; s/^/  \x22/; s/$/\x22;/' OUT.ndjson | sed '$ s/;$//'
>>
    the printed lines replace the body of the list. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJsonTerm ExportJsonEnv TemplateContract LeanAst LeanFormat
  LeanQuotient LeanTranslate LeanNorm LeanBack.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Local Notation "x <- m ;; k" := (match m with Some x => k | None => None end)
  (at level 100, m at next level, right associativity, only parsing).

Definition unlines (ls : list string) : string :=
  fold_right (fun l acc => String.append l (String.String Byte.x0a acc)) String.EmptyString ls.

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

(** ** The fixtures *)

(** [ctor_param_conv] *)
Definition ctor_param_conv_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""in"":1,""str"":{""pre"":0,""str"":""α""}}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""il"":3,""succ"":2}";
  "{""ie"":0,""sort"":3}";
  "{""bvar"":0,""ie"":1}";
  "{""ie"":2,""lam"":{""binderInfo"":""default"",""body"":1,""name"":1,""type"":0}}";
  "{""ie"":3,""sort"":2}";
  "{""app"":{""arg"":3,""fn"":2},""ie"":4}";
  "{""bvar"":0,""ie"":5}";
  "{""ie"":6,""lam"":{""binderInfo"":""default"",""body"":5,""name"":1,""type"":4}}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirectCtorParams""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Box\"",\""mk\""]@0""}}";
  "{""ie"":7,""sort"":2}";
  "{""ie"":8,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":8,""name"":1,""type"":7},""ie"":9}";
  "{""rconst"":{""body"":6,""name"":4,""type"":9,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}";
  "{""in"":5,""str"":{""pre"":0,""str"":""a""}}";
  "{""bvar"":0,""ie"":10}";
  "{""ie"":11,""sort"":2}";
  "{""bvar"":0,""ie"":12}";
  "{""bvar"":2,""ie"":13}";
  "{""bvar"":1,""ie"":14}";
  "{""app"":{""arg"":14,""fn"":13},""ie"":15}";
  "{""forallE"":{""binderInfo"":""default"",""body"":15,""name"":5,""type"":12},""ie"":16}";
  "{""forallE"":{""binderInfo"":""default"",""body"":16,""name"":1,""type"":11},""ie"":17}";
  "{""bvar"":1,""ie"":18}";
  "{""ie"":19,""sort"":2}";
  "{""ie"":20,""sort"":2}";
  "{""ie"":21,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":21,""name"":1,""type"":20},""ie"":22}";
  "{""in"":6,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":7,""num"":{""i"":0,""pre"":6}}";
  "{""in"":8,""str"":{""pre"":7,""str"":""[\""Box\""]@0""}}";
  "{""ie"":23,""sort"":2}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[{""body"":null,""name"":5,""type"":10}],""arity"":1,""indices"":[],""name"":""Box.mk"",""type"":17}],""indices"":[],""kelim"":""any"",""name"":""Box"",""projs"":[{""name"":""a"",""type"":18}],""sort"":19,""type"":22}],""finite"":""bifinite"",""name"":8,""npars"":1,""params"":[{""body"":null,""name"":1,""type"":23}],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""ie"":24,""sort"":2}";
  "{""in"":9,""str"":{""pre"":0,""str"":""motive""}}";
  "{""in"":10,""str"":{""pre"":0,""str"":""t""}}";
  "{""ie"":25,""ind"":{""idx"":0,""name"":8,""us"":[]}}";
  "{""bvar"":0,""ie"":26}";
  "{""app"":{""arg"":26,""fn"":25},""ie"":27}";
  "{""in"":11,""num"":{""i"":0,""pre"":0}}";
  "{""il"":4,""param"":11}";
  "{""il"":5,""succ"":4}";
  "{""ie"":28,""sort"":5}";
  "{""forallE"":{""binderInfo"":""default"",""body"":28,""name"":10,""type"":27},""ie"":29}";
  "{""in"":12,""str"":{""pre"":0,""str"":""mk""}}";
  "{""bvar"":1,""ie"":30}";
  "{""bvar"":1,""ie"":31}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":8,""us"":[]},""ie"":32}";
  "{""bvar"":2,""ie"":33}";
  "{""app"":{""arg"":33,""fn"":32},""ie"":34}";
  "{""bvar"":0,""ie"":35}";
  "{""app"":{""arg"":35,""fn"":34},""ie"":36}";
  "{""app"":{""arg"":36,""fn"":31},""ie"":37}";
  "{""forallE"":{""binderInfo"":""default"",""body"":37,""name"":5,""type"":30},""ie"":38}";
  "{""ie"":39,""ind"":{""idx"":0,""name"":8,""us"":[]}}";
  "{""bvar"":2,""ie"":40}";
  "{""app"":{""arg"":40,""fn"":39},""ie"":41}";
  "{""ie"":42,""sort"":2}";
  "{""ie"":43,""ind"":{""idx"":0,""name"":8,""us"":[]}}";
  "{""bvar"":0,""ie"":44}";
  "{""app"":{""arg"":44,""fn"":43},""ie"":45}";
  "{""ie"":46,""sort"":5}";
  "{""forallE"":{""binderInfo"":""default"",""body"":46,""name"":10,""type"":45},""ie"":47}";
  "{""bvar"":1,""ie"":48}";
  "{""bvar"":1,""ie"":49}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":8,""us"":[]},""ie"":50}";
  "{""bvar"":2,""ie"":51}";
  "{""app"":{""arg"":51,""fn"":50},""ie"":52}";
  "{""bvar"":0,""ie"":53}";
  "{""app"":{""arg"":53,""fn"":52},""ie"":54}";
  "{""app"":{""arg"":54,""fn"":49},""ie"":55}";
  "{""forallE"":{""binderInfo"":""default"",""body"":55,""name"":5,""type"":48},""ie"":56}";
  "{""bvar"":2,""ie"":57}";
  "{""bvar"":1,""ie"":58}";
  "{""bvar"":0,""ie"":59}";
  "{""app"":{""arg"":59,""fn"":58},""ie"":60}";
  "{""ie"":61,""lam"":{""binderInfo"":""default"",""body"":60,""name"":5,""type"":57}}";
  "{""ie"":62,""lam"":{""binderInfo"":""default"",""body"":61,""name"":12,""type"":56}}";
  "{""ie"":63,""lam"":{""binderInfo"":""default"",""body"":62,""name"":9,""type"":47}}";
  "{""ie"":64,""lam"":{""binderInfo"":""default"",""body"":63,""name"":1,""type"":42}}";
  "{""bvar"":3,""ie"":65}";
  "{""app"":{""arg"":65,""fn"":64},""ie"":66}";
  "{""bvar"":2,""ie"":67}";
  "{""app"":{""arg"":67,""fn"":66},""ie"":68}";
  "{""bvar"":1,""ie"":69}";
  "{""app"":{""arg"":69,""fn"":68},""ie"":70}";
  "{""bvar"":0,""ie"":71}";
  "{""ie"":72,""proj"":{""idx"":0,""ind"":0,""npars"":1,""struct"":71,""typeName"":8}}";
  "{""app"":{""arg"":72,""fn"":70},""ie"":73}";
  "{""ie"":74,""lam"":{""binderInfo"":""default"",""body"":73,""name"":10,""type"":41}}";
  "{""ie"":75,""lam"":{""binderInfo"":""default"",""body"":74,""name"":12,""type"":38}}";
  "{""ie"":76,""lam"":{""binderInfo"":""default"",""body"":75,""name"":9,""type"":29}}";
  "{""ie"":77,""lam"":{""binderInfo"":""default"",""body"":76,""name"":1,""type"":24}}";
  "{""in"":13,""str"":{""pre"":7,""str"":""Rec""}}";
  "{""in"":14,""str"":{""pre"":13,""str"":""[\""Box\"",\""rec\""]@0""}}";
  "{""ie"":78,""sort"":2}";
  "{""ie"":79,""ind"":{""idx"":0,""name"":8,""us"":[]}}";
  "{""bvar"":0,""ie"":80}";
  "{""app"":{""arg"":80,""fn"":79},""ie"":81}";
  "{""ie"":82,""sort"":5}";
  "{""forallE"":{""binderInfo"":""default"",""body"":82,""name"":10,""type"":81},""ie"":83}";
  "{""bvar"":1,""ie"":84}";
  "{""bvar"":1,""ie"":85}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":8,""us"":[]},""ie"":86}";
  "{""bvar"":2,""ie"":87}";
  "{""app"":{""arg"":87,""fn"":86},""ie"":88}";
  "{""bvar"":0,""ie"":89}";
  "{""app"":{""arg"":89,""fn"":88},""ie"":90}";
  "{""app"":{""arg"":90,""fn"":85},""ie"":91}";
  "{""forallE"":{""binderInfo"":""default"",""body"":91,""name"":5,""type"":84},""ie"":92}";
  "{""ie"":93,""ind"":{""idx"":0,""name"":8,""us"":[]}}";
  "{""bvar"":2,""ie"":94}";
  "{""app"":{""arg"":94,""fn"":93},""ie"":95}";
  "{""bvar"":2,""ie"":96}";
  "{""bvar"":0,""ie"":97}";
  "{""app"":{""arg"":97,""fn"":96},""ie"":98}";
  "{""forallE"":{""binderInfo"":""default"",""body"":98,""name"":10,""type"":95},""ie"":99}";
  "{""forallE"":{""binderInfo"":""default"",""body"":99,""name"":12,""type"":92},""ie"":100}";
  "{""forallE"":{""binderInfo"":""default"",""body"":100,""name"":9,""type"":83},""ie"":101}";
  "{""forallE"":{""binderInfo"":""default"",""body"":101,""name"":1,""type"":78},""ie"":102}";
  "{""in"":15,""str"":{""pre"":0,""str"":""u""}}";
  "{""rconst"":{""body"":77,""name"":14,""type"":102,""univs"":{""poly"":{""cstrs"":[{""l"":1,""r"":4,""type"":""le""}],""names"":[15]}}}}"
].

(** [12_universes] *)
Definition universes12_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":7}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":8}";
  "{""app"":{""arg"":8,""fn"":7},""ie"":9}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""five\""]@0""}}";
  "{""ie"":10,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""in"":6,""str"":{""pre"":0,""str"":""w0""}}";
  "{""in"":7,""str"":{""pre"":0,""str"":""w1""}}";
  "{""in"":8,""str"":{""pre"":0,""str"":""w2""}}";
  "{""in"":9,""str"":{""pre"":0,""str"":""w3""}}";
  "{""in"":10,""str"":{""pre"":0,""str"":""w4""}}";
  "{""in"":11,""str"":{""pre"":0,""str"":""w5""}}";
  "{""in"":12,""str"":{""pre"":0,""str"":""w6""}}";
  "{""in"":13,""str"":{""pre"":0,""str"":""w7""}}";
  "{""in"":14,""str"":{""pre"":0,""str"":""w8""}}";
  "{""in"":15,""str"":{""pre"":0,""str"":""w9""}}";
  "{""in"":16,""str"":{""pre"":0,""str"":""w10""}}";
  "{""in"":17,""str"":{""pre"":0,""str"":""w11""}}";
  "{""in"":18,""num"":{""i"":0,""pre"":0}}";
  "{""il"":3,""param"":18}";
  "{""in"":19,""num"":{""i"":1,""pre"":0}}";
  "{""il"":4,""param"":19}";
  "{""in"":20,""num"":{""i"":2,""pre"":0}}";
  "{""il"":5,""param"":20}";
  "{""in"":21,""num"":{""i"":3,""pre"":0}}";
  "{""il"":6,""param"":21}";
  "{""in"":22,""num"":{""i"":4,""pre"":0}}";
  "{""il"":7,""param"":22}";
  "{""in"":23,""num"":{""i"":5,""pre"":0}}";
  "{""il"":8,""param"":23}";
  "{""in"":24,""num"":{""i"":6,""pre"":0}}";
  "{""il"":9,""param"":24}";
  "{""in"":25,""num"":{""i"":7,""pre"":0}}";
  "{""il"":10,""param"":25}";
  "{""in"":26,""num"":{""i"":8,""pre"":0}}";
  "{""il"":11,""param"":26}";
  "{""in"":27,""num"":{""i"":9,""pre"":0}}";
  "{""il"":12,""param"":27}";
  "{""in"":28,""num"":{""i"":10,""pre"":0}}";
  "{""il"":13,""param"":28}";
  "{""in"":29,""num"":{""i"":11,""pre"":0}}";
  "{""il"":14,""param"":29}";
  "{""rconst"":{""body"":9,""name"":5,""type"":10,""univs"":{""poly"":{""cstrs"":[{""l"":1,""r"":3,""type"":""le""},{""l"":1,""r"":4,""type"":""le""},{""l"":1,""r"":5,""type"":""le""},{""l"":1,""r"":6,""type"":""le""},{""l"":1,""r"":7,""type"":""le""},{""l"":1,""r"":8,""type"":""le""},{""l"":1,""r"":9,""type"":""le""},{""l"":1,""r"":10,""type"":""le""},{""l"":1,""r"":11,""type"":""le""},{""l"":1,""r"":12,""type"":""le""},{""l"":1,""r"":13,""type"":""le""},{""l"":1,""r"":14,""type"":""le""}],""names"":[6,7,8,9,10,11,12,13,14,15,16,17]}}}}"
].

(** [axiom] *)
Definition axiom_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""five\""]@0""}}";
  "{""ie"":7,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""rconst"":{""body"":null,""name"":5,""type"":7,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** [letE] *)
Definition letE_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":7}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":8}";
  "{""app"":{""arg"":8,""fn"":7},""ie"":9}";
  "{""ie"":10,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":0,""ie"":11}";
  "{""ie"":12,""letE"":{""body"":11,""name"":1,""nondep"":false,""type"":10,""value"":9}}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""five\""]@0""}}";
  "{""ie"":13,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""rconst"":{""body"":12,""name"":5,""type"":13,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** [mdata] *)
Definition mdata_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":7}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":8}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":9}";
  "{""app"":{""arg"":9,""fn"":8},""ie"":10}";
  "{""app"":{""arg"":10,""fn"":7},""ie"":11}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""five\""]@0""}}";
  "{""ie"":12,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""rconst"":{""body"":11,""name"":5,""type"":12,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** [natVal_5] *)
Definition natVal_5_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":7}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":8}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":9}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":10}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":11}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":12}";
  "{""app"":{""arg"":12,""fn"":11},""ie"":13}";
  "{""app"":{""arg"":13,""fn"":10},""ie"":14}";
  "{""app"":{""arg"":14,""fn"":9},""ie"":15}";
  "{""app"":{""arg"":15,""fn"":8},""ie"":16}";
  "{""app"":{""arg"":16,""fn"":7},""ie"":17}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""five\""]@0""}}";
  "{""ie"":18,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""rconst"":{""body"":17,""name"":5,""type"":18,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** [natVal_int_7] *)
Definition natVal_int_7_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":7}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":8}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":9}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":10}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":11}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":12}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":13}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":14}";
  "{""app"":{""arg"":14,""fn"":13},""ie"":15}";
  "{""app"":{""arg"":15,""fn"":12},""ie"":16}";
  "{""app"":{""arg"":16,""fn"":11},""ie"":17}";
  "{""app"":{""arg"":17,""fn"":10},""ie"":18}";
  "{""app"":{""arg"":18,""fn"":9},""ie"":19}";
  "{""app"":{""arg"":19,""fn"":8},""ie"":20}";
  "{""app"":{""arg"":20,""fn"":7},""ie"":21}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""five\""]@0""}}";
  "{""ie"":22,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""rconst"":{""body"":21,""name"":5,""type"":22,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** [no_recs_nonrec] *)
Definition no_recs_nonrec_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""bifinite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}"
].

(** [opaque] *)
Definition opaque_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":7}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":8}";
  "{""app"":{""arg"":8,""fn"":7},""ie"":9}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""five\""]@0""}}";
  "{""ie"":10,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""rconst"":{""body"":9,""name"":5,""type"":10,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** [sort_imax_max_poly] *)
Definition sort_imax_max_poly_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""in"":5,""num"":{""i"":0,""pre"":0}}";
  "{""il"":3,""param"":5}";
  "{""il"":4,""succ"":3}";
  "{""il"":5,""succ"":4}";
  "{""in"":6,""num"":{""i"":1,""pre"":0}}";
  "{""il"":6,""param"":6}";
  "{""il"":7,""succ"":6}";
  "{""il"":8,""succ"":7}";
  "{""il"":9,""max"":[5,8]}";
  "{""ie"":7,""sort"":9}";
  "{""ie"":8,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":9,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":9,""name"":1,""type"":8},""ie"":10}";
  "{""ie"":11,""lam"":{""binderInfo"":""default"",""body"":10,""name"":1,""type"":7}}";
  "{""in"":7,""str"":{""pre"":3,""str"":""[\""poly\""]@0""}}";
  "{""ie"":12,""sort"":9}";
  "{""ie"":13,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":13,""name"":1,""type"":12},""ie"":14}";
  "{""in"":8,""str"":{""pre"":0,""str"":""u""}}";
  "{""in"":9,""str"":{""pre"":0,""str"":""v""}}";
  "{""rconst"":{""body"":11,""name"":7,""type"":14,""univs"":{""poly"":{""cstrs"":[{""l"":1,""r"":3,""type"":""le""},{""l"":1,""r"":6,""type"":""le""}],""names"":[8,9]}}}}"
].

(** [weird_name] *)
Definition weird_name_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":7}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":8}";
  "{""app"":{""arg"":8,""fn"":7},""ie"":9}";
  "{""in"":5,""str"":{""pre"":3,""str"":""[\""weird \\\""q\\\"" \\\\ \\u0001 \\u007f λ\"",3]@0""}}";
  "{""ie"":10,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""rconst"":{""body"":9,""name"":5,""type"":10,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** The Lean export [pipeline/fixtures/lean/crafted/ctor_param_conv.ndjson]. *)
Definition ctor_param_conv_lean : list string := [
  "{""meta"":{""exporter"":{""name"":""lean4export"",""version"":""3.1.0""},""format"":{""version"":""3.1.0""},""lean"":{""githash"":""819816b2e0a3bf405af45ae5c7af2491d8f5bee6"",""version"":""4.33.1""}}}";
  "{""in"":1,""str"":{""pre"":0,""str"":""Box""}}";
  "{""in"":2,""str"":{""pre"":0,""str"":""α""}}";
  "{""il"":1,""succ"":0}";
  "{""ie"":0,""sort"":1}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":2,""type"":0},""ie"":1}";
  "{""in"":3,""str"":{""pre"":1,""str"":""mk""}}";
  "{""in"":4,""str"":{""pre"":0,""str"":""a""}}";
  "{""bvar"":0,""ie"":2}";
  "{""const"":{""name"":1,""us"":[]},""ie"":3}";
  "{""bvar"":1,""ie"":4}";
  "{""app"":{""arg"":4,""fn"":3},""ie"":5}";
  "{""forallE"":{""binderInfo"":""default"",""body"":5,""name"":4,""type"":2},""ie"":6}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":6,""name"":2,""type"":0},""ie"":7}";
  "{""in"":5,""str"":{""pre"":1,""str"":""rec""}}";
  "{""in"":6,""str"":{""pre"":0,""str"":""u""}}";
  "{""il"":2,""param"":6}";
  "{""in"":7,""str"":{""pre"":0,""str"":""motive""}}";
  "{""in"":8,""str"":{""pre"":0,""str"":""t""}}";
  "{""app"":{""arg"":2,""fn"":3},""ie"":8}";
  "{""ie"":9,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":9,""name"":8,""type"":8},""ie"":10}";
  "{""in"":9,""str"":{""pre"":0,""str"":""mk""}}";
  "{""const"":{""name"":3,""us"":[]},""ie"":11}";
  "{""bvar"":2,""ie"":12}";
  "{""app"":{""arg"":12,""fn"":11},""ie"":13}";
  "{""app"":{""arg"":2,""fn"":13},""ie"":14}";
  "{""app"":{""arg"":14,""fn"":4},""ie"":15}";
  "{""forallE"":{""binderInfo"":""default"",""body"":15,""name"":4,""type"":4},""ie"":16}";
  "{""app"":{""arg"":12,""fn"":3},""ie"":17}";
  "{""app"":{""arg"":2,""fn"":12},""ie"":18}";
  "{""forallE"":{""binderInfo"":""default"",""body"":18,""name"":8,""type"":17},""ie"":19}";
  "{""forallE"":{""binderInfo"":""default"",""body"":19,""name"":9,""type"":16},""ie"":20}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":20,""name"":7,""type"":10},""ie"":21}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":21,""name"":2,""type"":0},""ie"":22}";
  "{""app"":{""arg"":2,""fn"":4},""ie"":23}";
  "{""ie"":24,""lam"":{""binderInfo"":""default"",""body"":23,""name"":4,""type"":12}}";
  "{""ie"":25,""lam"":{""binderInfo"":""default"",""body"":24,""name"":9,""type"":16}}";
  "{""ie"":26,""lam"":{""binderInfo"":""default"",""body"":25,""name"":7,""type"":10}}";
  "{""ie"":27,""lam"":{""binderInfo"":""default"",""body"":26,""name"":2,""type"":0}}";
  "{""il"":3,""succ"":1}";
  "{""ie"":28,""sort"":3}";
  "{""ie"":29,""lam"":{""binderInfo"":""default"",""body"":2,""name"":2,""type"":28}}";
  "{""ie"":30,""app"":{""arg"":0,""fn"":29}}";
  "{""ie"":31,""forallE"":{""binderInfo"":""implicit"",""body"":6,""name"":2,""type"":30}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":1,""isUnsafe"":false,""levelParams"":[],""name"":3,""numFields"":1,""numParams"":1,""type"":31}],""recs"":[{""all"":[1],""isUnsafe"":false,""k"":false,""levelParams"":[6],""name"":5,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":1,""rules"":[{""ctor"":3,""nfields"":1,""rhs"":27}],""type"":22}],""types"":[{""all"":[1],""ctors"":[3],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":1,""numIndices"":0,""numNested"":0,""numParams"":1,""type"":1}]}}"
].

(** [12_universes.ndjson] *)
Definition universes12_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""in"": 20, ""str"": {""pre"": 0, ""str"": ""w0""}}";
  "{""in"": 21, ""str"": {""pre"": 0, ""str"": ""w1""}}";
  "{""in"": 22, ""str"": {""pre"": 0, ""str"": ""w2""}}";
  "{""in"": 23, ""str"": {""pre"": 0, ""str"": ""w3""}}";
  "{""in"": 24, ""str"": {""pre"": 0, ""str"": ""w4""}}";
  "{""in"": 25, ""str"": {""pre"": 0, ""str"": ""w5""}}";
  "{""in"": 26, ""str"": {""pre"": 0, ""str"": ""w6""}}";
  "{""in"": 27, ""str"": {""pre"": 0, ""str"": ""w7""}}";
  "{""in"": 28, ""str"": {""pre"": 0, ""str"": ""w8""}}";
  "{""in"": 29, ""str"": {""pre"": 0, ""str"": ""w9""}}";
  "{""in"": 30, ""str"": {""pre"": 0, ""str"": ""w10""}}";
  "{""in"": 31, ""str"": {""pre"": 0, ""str"": ""w11""}}";
  "{""ie"": 3, ""natVal"": ""1""}";
  "{""def"": {""name"": 5, ""levelParams"": [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], ""type"": 1, ""value"": 3, ""hints"": ""opaque"", ""safety"": ""safe"", ""all"": [5]}}"
].

(** [axiom.ndjson] *)
Definition axiom_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""axiom"": {""name"": 5, ""levelParams"": [], ""type"": 1, ""isUnsafe"": false}}"
].

(** [letE.ndjson] *)
Definition letE_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""ie"": 3, ""natVal"": ""1""}";
  "{""ie"": 4, ""bvar"": 0}";
  "{""ie"": 5, ""letE"": {""name"": 4, ""type"": 1, ""value"": 3, ""body"": 4, ""nondep"": true}}";
  "{""def"": {""name"": 5, ""levelParams"": [], ""type"": 1, ""value"": 5, ""hints"": ""opaque"", ""safety"": ""safe"", ""all"": [5]}}"
].

(** [mdata.ndjson] *)
Definition mdata_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""ie"": 3, ""natVal"": ""2""}";
  "{""ie"": 4, ""mdata"": {""data"": {""k"": 1}, ""expr"": 3}}";
  "{""def"": {""name"": 5, ""levelParams"": [], ""type"": 1, ""value"": 4, ""hints"": ""opaque"", ""safety"": ""safe"", ""all"": [5]}}"
].

(** [natVal_5.ndjson] *)
Definition natVal_5_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""ie"": 3, ""natVal"": ""5""}";
  "{""def"": {""name"": 5, ""levelParams"": [], ""type"": 1, ""value"": 3, ""hints"": ""opaque"", ""safety"": ""safe"", ""all"": [5]}}"
].

(** [natVal_int_7.ndjson] *)
Definition natVal_int_7_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""ie"": 3, ""natVal"": 7}";
  "{""def"": {""name"": 5, ""levelParams"": [], ""type"": 1, ""value"": 3, ""hints"": ""opaque"", ""safety"": ""safe"", ""all"": [5]}}"
].

(** [no_recs_nonrec.ndjson] *)
Definition no_recs_nonrec_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": false, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}"
].

(** [opaque.ndjson] *)
Definition opaque_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""ie"": 3, ""natVal"": ""1""}";
  "{""opaque"": {""name"": 5, ""levelParams"": [], ""type"": 1, ""value"": 3, ""isUnsafe"": false, ""all"": [5]}}"
].

(** [sort_imax_max_poly.ndjson] *)
Definition sort_imax_max_poly_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""ie"": 3, ""sort"": 6}";
  "{""ie"": 4, ""sort"": 7}";
  "{""ie"": 5, ""forallE"": {""name"": 4, ""type"": 3, ""body"": 0, ""binderInfo"": ""default""}}";
  "{""ie"": 6, ""lam"": {""name"": 4, ""type"": 3, ""body"": 2, ""binderInfo"": ""implicit""}}";
  "{""def"": {""name"": 8, ""levelParams"": [6, 7], ""type"": 5, ""value"": 6, ""hints"": ""opaque"", ""safety"": ""safe"", ""all"": [8]}}"
].

(** [weird_name.ndjson] *)
Definition weird_name_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Nat""}}";
  "{""in"": 2, ""str"": {""pre"": 1, ""str"": ""zero""}}";
  "{""in"": 3, ""str"": {""pre"": 1, ""str"": ""succ""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""n""}}";
  "{""in"": 5, ""str"": {""pre"": 0, ""str"": ""five""}}";
  "{""in"": 6, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 7, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 8, ""str"": {""pre"": 0, ""str"": ""poly""}}";
  "{""in"": 9, ""str"": {""pre"": 0, ""str"": ""weird \""q\"" \\ \u0001  λ""}}";
  "{""in"": 10, ""num"": {""pre"": 9, ""i"": 3}}";
  "{""il"": 1, ""succ"": 0}";
  "{""il"": 2, ""param"": 6}";
  "{""il"": 3, ""param"": 7}";
  "{""il"": 4, ""imax"": [2, 3]}";
  "{""il"": 5, ""max"": [2, 3]}";
  "{""il"": 6, ""succ"": 4}";
  "{""il"": 7, ""succ"": 5}";
  "{""ie"": 0, ""sort"": 1}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": []}}";
  "{""ie"": 2, ""forallE"": {""name"": 4, ""type"": 1, ""body"": 1, ""binderInfo"": ""default""}}";
  "{""inductive"": {""types"": [{""name"": 1, ""levelParams"": [], ""type"": 0, ""numParams"": 0, ""numIndices"": 0, ""all"": [1], ""ctors"": [2, 3], ""numNested"": 0, ""isRec"": true, ""isUnsafe"": false, ""isReflexive"": false}], ""ctors"": [{""name"": 2, ""levelParams"": [], ""type"": 1, ""induct"": 1, ""cidx"": 0, ""numParams"": 0, ""numFields"": 0, ""isUnsafe"": false}, {""name"": 3, ""levelParams"": [], ""type"": 2, ""induct"": 1, ""cidx"": 1, ""numParams"": 0, ""numFields"": 1, ""isUnsafe"": false}], ""recs"": []}}";
  "{""ie"": 3, ""natVal"": ""1""}";
  "{""def"": {""name"": 10, ""levelParams"": [], ""type"": 1, ""value"": 3, ""hints"": ""opaque"", ""safety"": ""safe"", ""all"": [10]}}"
].

(** [recursors] *)
Definition recursors_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""n""}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":1,""ie"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":1,""type"":2},""ie"":4}";
  "{""il"":1,""succ"":0}";
  "{""il"":2,""succ"":1}";
  "{""ie"":5,""sort"":2}";
  "{""ie"":6,""sort"":2}";
  "{""in"":2,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":3,""num"":{""i"":0,""pre"":2}}";
  "{""in"":4,""str"":{""pre"":3,""str"":""[\""Nat\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[],""name"":""Nat.zero"",""type"":0},{""args"":[{""body"":null,""name"":1,""type"":1}],""arity"":1,""indices"":[],""name"":""Nat.succ"",""type"":4}],""indices"":[],""kelim"":""any"",""name"":""Nat"",""projs"":[],""sort"":5,""type"":6}],""finite"":""finite"",""name"":4,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""in"":5,""str"":{""pre"":0,""str"":""Nat.rec""}}";
  "{""in"":6,""str"":{""pre"":0,""str"":""motive""}}";
  "{""in"":7,""str"":{""pre"":0,""str"":""t""}}";
  "{""ie"":7,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""in"":8,""num"":{""i"":0,""pre"":0}}";
  "{""il"":3,""param"":8}";
  "{""il"":4,""succ"":3}";
  "{""ie"":8,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":8,""name"":7,""type"":7},""ie"":9}";
  "{""in"":9,""str"":{""pre"":0,""str"":""zero""}}";
  "{""bvar"":0,""ie"":10}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":11}";
  "{""app"":{""arg"":11,""fn"":10},""ie"":12}";
  "{""in"":10,""str"":{""pre"":0,""str"":""succ""}}";
  "{""ie"":13,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""in"":11,""str"":{""pre"":0,""str"":""n_ih""}}";
  "{""bvar"":2,""ie"":14}";
  "{""bvar"":0,""ie"":15}";
  "{""app"":{""arg"":15,""fn"":14},""ie"":16}";
  "{""bvar"":3,""ie"":17}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":18}";
  "{""bvar"":1,""ie"":19}";
  "{""app"":{""arg"":19,""fn"":18},""ie"":20}";
  "{""app"":{""arg"":20,""fn"":17},""ie"":21}";
  "{""forallE"":{""binderInfo"":""default"",""body"":21,""name"":11,""type"":16},""ie"":22}";
  "{""forallE"":{""binderInfo"":""default"",""body"":22,""name"":1,""type"":13},""ie"":23}";
  "{""ie"":24,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":3,""ie"":25}";
  "{""bvar"":0,""ie"":26}";
  "{""app"":{""arg"":26,""fn"":25},""ie"":27}";
  "{""forallE"":{""binderInfo"":""default"",""body"":27,""name"":7,""type"":24},""ie"":28}";
  "{""forallE"":{""binderInfo"":""default"",""body"":28,""name"":10,""type"":23},""ie"":29}";
  "{""forallE"":{""binderInfo"":""default"",""body"":29,""name"":9,""type"":12},""ie"":30}";
  "{""forallE"":{""binderInfo"":""default"",""body"":30,""name"":6,""type"":9},""ie"":31}";
  "{""ie"":32,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":33,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":33,""name"":7,""type"":32},""ie"":34}";
  "{""bvar"":0,""ie"":35}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":36}";
  "{""app"":{""arg"":36,""fn"":35},""ie"":37}";
  "{""ie"":38,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":39}";
  "{""bvar"":0,""ie"":40}";
  "{""app"":{""arg"":40,""fn"":39},""ie"":41}";
  "{""bvar"":3,""ie"":42}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":43}";
  "{""bvar"":1,""ie"":44}";
  "{""app"":{""arg"":44,""fn"":43},""ie"":45}";
  "{""app"":{""arg"":45,""fn"":42},""ie"":46}";
  "{""forallE"":{""binderInfo"":""default"",""body"":46,""name"":11,""type"":41},""ie"":47}";
  "{""forallE"":{""binderInfo"":""default"",""body"":47,""name"":1,""type"":38},""ie"":48}";
  "{""ie"":49,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":4,""ie"":50}";
  "{""bvar"":0,""ie"":51}";
  "{""app"":{""arg"":51,""fn"":50},""ie"":52}";
  "{""bvar"":0,""ie"":53}";
  "{""ie"":54,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":55,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":55,""name"":7,""type"":54},""ie"":56}";
  "{""bvar"":0,""ie"":57}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":58}";
  "{""app"":{""arg"":58,""fn"":57},""ie"":59}";
  "{""ie"":60,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":61}";
  "{""bvar"":0,""ie"":62}";
  "{""app"":{""arg"":62,""fn"":61},""ie"":63}";
  "{""bvar"":3,""ie"":64}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":65}";
  "{""bvar"":1,""ie"":66}";
  "{""app"":{""arg"":66,""fn"":65},""ie"":67}";
  "{""app"":{""arg"":67,""fn"":64},""ie"":68}";
  "{""forallE"":{""binderInfo"":""default"",""body"":68,""name"":11,""type"":63},""ie"":69}";
  "{""forallE"":{""binderInfo"":""default"",""body"":69,""name"":1,""type"":60},""ie"":70}";
  "{""bvar"":1,""ie"":71}";
  "{""ie"":72,""lam"":{""binderInfo"":""default"",""body"":71,""name"":10,""type"":70}}";
  "{""ie"":73,""lam"":{""binderInfo"":""default"",""body"":72,""name"":9,""type"":59}}";
  "{""ie"":74,""lam"":{""binderInfo"":""default"",""body"":73,""name"":6,""type"":56}}";
  "{""bvar"":3,""ie"":75}";
  "{""app"":{""arg"":75,""fn"":74},""ie"":76}";
  "{""bvar"":2,""ie"":77}";
  "{""app"":{""arg"":77,""fn"":76},""ie"":78}";
  "{""bvar"":1,""ie"":79}";
  "{""app"":{""arg"":79,""fn"":78},""ie"":80}";
  "{""ie"":81,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":82,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":82,""name"":7,""type"":81},""ie"":83}";
  "{""bvar"":0,""ie"":84}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":85}";
  "{""app"":{""arg"":85,""fn"":84},""ie"":86}";
  "{""ie"":87,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":88}";
  "{""bvar"":0,""ie"":89}";
  "{""app"":{""arg"":89,""fn"":88},""ie"":90}";
  "{""bvar"":3,""ie"":91}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":92}";
  "{""bvar"":1,""ie"":93}";
  "{""app"":{""arg"":93,""fn"":92},""ie"":94}";
  "{""app"":{""arg"":94,""fn"":91},""ie"":95}";
  "{""forallE"":{""binderInfo"":""default"",""body"":95,""name"":11,""type"":90},""ie"":96}";
  "{""forallE"":{""binderInfo"":""default"",""body"":96,""name"":1,""type"":87},""ie"":97}";
  "{""ie"":98,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":1,""ie"":99}";
  "{""bvar"":0,""ie"":100}";
  "{""app"":{""arg"":100,""fn"":99},""ie"":101}";
  "{""bvar"":9,""ie"":102}";
  "{""bvar"":3,""ie"":103}";
  "{""app"":{""arg"":103,""fn"":102},""ie"":104}";
  "{""bvar"":2,""ie"":105}";
  "{""app"":{""arg"":105,""fn"":104},""ie"":106}";
  "{""bvar"":1,""ie"":107}";
  "{""app"":{""arg"":107,""fn"":106},""ie"":108}";
  "{""bvar"":0,""ie"":109}";
  "{""app"":{""arg"":109,""fn"":108},""ie"":110}";
  "{""app"":{""arg"":110,""fn"":101},""ie"":111}";
  "{""ie"":112,""lam"":{""binderInfo"":""default"",""body"":111,""name"":1,""type"":98}}";
  "{""ie"":113,""lam"":{""binderInfo"":""default"",""body"":112,""name"":10,""type"":97}}";
  "{""ie"":114,""lam"":{""binderInfo"":""default"",""body"":113,""name"":9,""type"":86}}";
  "{""ie"":115,""lam"":{""binderInfo"":""default"",""body"":114,""name"":6,""type"":83}}";
  "{""bvar"":4,""ie"":116}";
  "{""app"":{""arg"":116,""fn"":115},""ie"":117}";
  "{""bvar"":3,""ie"":118}";
  "{""app"":{""arg"":118,""fn"":117},""ie"":119}";
  "{""bvar"":2,""ie"":120}";
  "{""app"":{""arg"":120,""fn"":119},""ie"":121}";
  "{""bvar"":0,""ie"":122}";
  "{""app"":{""arg"":122,""fn"":121},""ie"":123}";
  "{""case"":{""branches"":[{""body"":80,""names"":[]},{""body"":123,""names"":[{""name"":1}]}],""ind"":{""idx"":0,""name"":4},""npar"":0,""pred"":{""invert"":[],""names"":[{""name"":0}],""params"":[],""return"":52,""us"":[]},""relevance"":""relevant"",""scrut"":53},""ie"":124}";
  "{""ie"":125,""lam"":{""binderInfo"":""default"",""body"":124,""name"":7,""type"":49}}";
  "{""ie"":126,""lam"":{""binderInfo"":""default"",""body"":125,""name"":10,""type"":48}}";
  "{""ie"":127,""lam"":{""binderInfo"":""default"",""body"":126,""name"":9,""type"":37}}";
  "{""ie"":128,""lam"":{""binderInfo"":""default"",""body"":127,""name"":6,""type"":34}}";
  "{""fix"":{""defs"":[{""body"":128,""name"":5,""rarg"":3,""type"":31}],""idx"":0},""ie"":129}";
  "{""in"":12,""str"":{""pre"":3,""str"":""Rec""}}";
  "{""in"":13,""str"":{""pre"":12,""str"":""[\""Nat\"",\""rec\""]@0""}}";
  "{""ie"":130,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":131,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":131,""name"":7,""type"":130},""ie"":132}";
  "{""bvar"":0,""ie"":133}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":4,""us"":[]},""ie"":134}";
  "{""app"":{""arg"":134,""fn"":133},""ie"":135}";
  "{""ie"":136,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":137}";
  "{""bvar"":0,""ie"":138}";
  "{""app"":{""arg"":138,""fn"":137},""ie"":139}";
  "{""bvar"":3,""ie"":140}";
  "{""construct"":{""cidx"":1,""idx"":0,""name"":4,""us"":[]},""ie"":141}";
  "{""bvar"":1,""ie"":142}";
  "{""app"":{""arg"":142,""fn"":141},""ie"":143}";
  "{""app"":{""arg"":143,""fn"":140},""ie"":144}";
  "{""forallE"":{""binderInfo"":""default"",""body"":144,""name"":11,""type"":139},""ie"":145}";
  "{""forallE"":{""binderInfo"":""default"",""body"":145,""name"":1,""type"":136},""ie"":146}";
  "{""ie"":147,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":3,""ie"":148}";
  "{""bvar"":0,""ie"":149}";
  "{""app"":{""arg"":149,""fn"":148},""ie"":150}";
  "{""forallE"":{""binderInfo"":""default"",""body"":150,""name"":7,""type"":147},""ie"":151}";
  "{""forallE"":{""binderInfo"":""default"",""body"":151,""name"":10,""type"":146},""ie"":152}";
  "{""forallE"":{""binderInfo"":""default"",""body"":152,""name"":9,""type"":135},""ie"":153}";
  "{""forallE"":{""binderInfo"":""default"",""body"":153,""name"":6,""type"":132},""ie"":154}";
  "{""in"":14,""str"":{""pre"":0,""str"":""u""}}";
  "{""rconst"":{""body"":129,""name"":13,""type"":154,""univs"":{""poly"":{""cstrs"":[{""l"":1,""r"":3,""type"":""le""}],""names"":[14]}}}}";
  "{""in"":15,""str"":{""pre"":0,""str"":""right""}}";
  "{""bvar"":1,""ie"":155}";
  "{""in"":16,""str"":{""pre"":0,""str"":""left""}}";
  "{""bvar"":0,""ie"":156}";
  "{""in"":17,""str"":{""pre"":0,""str"":""A""}}";
  "{""il"":5,""succ"":4}";
  "{""ie"":157,""sort"":5}";
  "{""bvar"":0,""ie"":158}";
  "{""bvar"":1,""ie"":159}";
  "{""bvar"":3,""ie"":160}";
  "{""bvar"":2,""ie"":161}";
  "{""app"":{""arg"":161,""fn"":160},""ie"":162}";
  "{""forallE"":{""binderInfo"":""default"",""body"":162,""name"":15,""type"":159},""ie"":163}";
  "{""forallE"":{""binderInfo"":""default"",""body"":163,""name"":16,""type"":158},""ie"":164}";
  "{""forallE"":{""binderInfo"":""default"",""body"":164,""name"":17,""type"":157},""ie"":165}";
  "{""bvar"":1,""ie"":166}";
  "{""bvar"":1,""ie"":167}";
  "{""ie"":168,""sort"":5}";
  "{""ie"":169,""sort"":5}";
  "{""ie"":170,""sort"":5}";
  "{""forallE"":{""binderInfo"":""default"",""body"":170,""name"":17,""type"":169},""ie"":171}";
  "{""in"":18,""str"":{""pre"":3,""str"":""[\""PairBox\""]@0""}}";
  "{""ie"":172,""sort"":5}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[{""body"":null,""name"":15,""type"":155},{""body"":null,""name"":16,""type"":156}],""arity"":2,""indices"":[],""name"":""PairBox.mk"",""type"":165}],""indices"":[],""kelim"":""any"",""name"":""PairBox"",""projs"":[{""name"":""left"",""type"":166},{""name"":""right"",""type"":167}],""sort"":168,""type"":171}],""finite"":""bifinite"",""name"":18,""npars"":1,""params"":[{""body"":null,""name"":17,""type"":172}],""univs"":{""poly"":{""cstrs"":[{""l"":1,""r"":3,""type"":""le""}],""names"":[14]}},""variance"":null}}";
  "{""in"":19,""num"":{""i"":1,""pre"":0}}";
  "{""il"":6,""param"":19}";
  "{""il"":7,""succ"":6}";
  "{""il"":8,""succ"":7}";
  "{""ie"":173,""sort"":8}";
  "{""ie"":174,""ind"":{""idx"":0,""name"":18,""us"":[6]}}";
  "{""bvar"":0,""ie"":175}";
  "{""app"":{""arg"":175,""fn"":174},""ie"":176}";
  "{""ie"":177,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":177,""name"":7,""type"":176},""ie"":178}";
  "{""in"":20,""str"":{""pre"":0,""str"":""mk""}}";
  "{""bvar"":1,""ie"":179}";
  "{""bvar"":2,""ie"":180}";
  "{""bvar"":2,""ie"":181}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":18,""us"":[6]},""ie"":182}";
  "{""bvar"":3,""ie"":183}";
  "{""app"":{""arg"":183,""fn"":182},""ie"":184}";
  "{""bvar"":1,""ie"":185}";
  "{""app"":{""arg"":185,""fn"":184},""ie"":186}";
  "{""bvar"":0,""ie"":187}";
  "{""app"":{""arg"":187,""fn"":186},""ie"":188}";
  "{""app"":{""arg"":188,""fn"":181},""ie"":189}";
  "{""forallE"":{""binderInfo"":""default"",""body"":189,""name"":15,""type"":180},""ie"":190}";
  "{""forallE"":{""binderInfo"":""default"",""body"":190,""name"":16,""type"":179},""ie"":191}";
  "{""ie"":192,""ind"":{""idx"":0,""name"":18,""us"":[6]}}";
  "{""bvar"":2,""ie"":193}";
  "{""app"":{""arg"":193,""fn"":192},""ie"":194}";
  "{""ie"":195,""sort"":8}";
  "{""ie"":196,""ind"":{""idx"":0,""name"":18,""us"":[6]}}";
  "{""bvar"":0,""ie"":197}";
  "{""app"":{""arg"":197,""fn"":196},""ie"":198}";
  "{""ie"":199,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":199,""name"":7,""type"":198},""ie"":200}";
  "{""bvar"":1,""ie"":201}";
  "{""bvar"":2,""ie"":202}";
  "{""bvar"":2,""ie"":203}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":18,""us"":[6]},""ie"":204}";
  "{""bvar"":3,""ie"":205}";
  "{""app"":{""arg"":205,""fn"":204},""ie"":206}";
  "{""bvar"":1,""ie"":207}";
  "{""app"":{""arg"":207,""fn"":206},""ie"":208}";
  "{""bvar"":0,""ie"":209}";
  "{""app"":{""arg"":209,""fn"":208},""ie"":210}";
  "{""app"":{""arg"":210,""fn"":203},""ie"":211}";
  "{""forallE"":{""binderInfo"":""default"",""body"":211,""name"":15,""type"":202},""ie"":212}";
  "{""forallE"":{""binderInfo"":""default"",""body"":212,""name"":16,""type"":201},""ie"":213}";
  "{""bvar"":2,""ie"":214}";
  "{""bvar"":3,""ie"":215}";
  "{""bvar"":2,""ie"":216}";
  "{""bvar"":1,""ie"":217}";
  "{""app"":{""arg"":217,""fn"":216},""ie"":218}";
  "{""bvar"":0,""ie"":219}";
  "{""app"":{""arg"":219,""fn"":218},""ie"":220}";
  "{""ie"":221,""lam"":{""binderInfo"":""default"",""body"":220,""name"":15,""type"":215}}";
  "{""ie"":222,""lam"":{""binderInfo"":""default"",""body"":221,""name"":16,""type"":214}}";
  "{""ie"":223,""lam"":{""binderInfo"":""default"",""body"":222,""name"":20,""type"":213}}";
  "{""ie"":224,""lam"":{""binderInfo"":""default"",""body"":223,""name"":6,""type"":200}}";
  "{""ie"":225,""lam"":{""binderInfo"":""default"",""body"":224,""name"":17,""type"":195}}";
  "{""bvar"":3,""ie"":226}";
  "{""app"":{""arg"":226,""fn"":225},""ie"":227}";
  "{""bvar"":2,""ie"":228}";
  "{""app"":{""arg"":228,""fn"":227},""ie"":229}";
  "{""bvar"":1,""ie"":230}";
  "{""app"":{""arg"":230,""fn"":229},""ie"":231}";
  "{""bvar"":0,""ie"":232}";
  "{""ie"":233,""proj"":{""idx"":0,""ind"":0,""npars"":1,""struct"":232,""typeName"":18}}";
  "{""app"":{""arg"":233,""fn"":231},""ie"":234}";
  "{""bvar"":0,""ie"":235}";
  "{""ie"":236,""proj"":{""idx"":1,""ind"":0,""npars"":1,""struct"":235,""typeName"":18}}";
  "{""app"":{""arg"":236,""fn"":234},""ie"":237}";
  "{""ie"":238,""lam"":{""binderInfo"":""default"",""body"":237,""name"":7,""type"":194}}";
  "{""ie"":239,""lam"":{""binderInfo"":""default"",""body"":238,""name"":20,""type"":191}}";
  "{""ie"":240,""lam"":{""binderInfo"":""default"",""body"":239,""name"":6,""type"":178}}";
  "{""ie"":241,""lam"":{""binderInfo"":""default"",""body"":240,""name"":17,""type"":173}}";
  "{""in"":21,""str"":{""pre"":12,""str"":""[\""PairBox\"",\""rec\""]@0""}}";
  "{""ie"":242,""sort"":8}";
  "{""ie"":243,""ind"":{""idx"":0,""name"":18,""us"":[6]}}";
  "{""bvar"":0,""ie"":244}";
  "{""app"":{""arg"":244,""fn"":243},""ie"":245}";
  "{""ie"":246,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":246,""name"":7,""type"":245},""ie"":247}";
  "{""bvar"":1,""ie"":248}";
  "{""bvar"":2,""ie"":249}";
  "{""bvar"":2,""ie"":250}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":18,""us"":[6]},""ie"":251}";
  "{""bvar"":3,""ie"":252}";
  "{""app"":{""arg"":252,""fn"":251},""ie"":253}";
  "{""bvar"":1,""ie"":254}";
  "{""app"":{""arg"":254,""fn"":253},""ie"":255}";
  "{""bvar"":0,""ie"":256}";
  "{""app"":{""arg"":256,""fn"":255},""ie"":257}";
  "{""app"":{""arg"":257,""fn"":250},""ie"":258}";
  "{""forallE"":{""binderInfo"":""default"",""body"":258,""name"":15,""type"":249},""ie"":259}";
  "{""forallE"":{""binderInfo"":""default"",""body"":259,""name"":16,""type"":248},""ie"":260}";
  "{""ie"":261,""ind"":{""idx"":0,""name"":18,""us"":[6]}}";
  "{""bvar"":2,""ie"":262}";
  "{""app"":{""arg"":262,""fn"":261},""ie"":263}";
  "{""bvar"":2,""ie"":264}";
  "{""bvar"":0,""ie"":265}";
  "{""app"":{""arg"":265,""fn"":264},""ie"":266}";
  "{""forallE"":{""binderInfo"":""default"",""body"":266,""name"":7,""type"":263},""ie"":267}";
  "{""forallE"":{""binderInfo"":""default"",""body"":267,""name"":20,""type"":260},""ie"":268}";
  "{""forallE"":{""binderInfo"":""default"",""body"":268,""name"":6,""type"":247},""ie"":269}";
  "{""forallE"":{""binderInfo"":""default"",""body"":269,""name"":17,""type"":242},""ie"":270}";
  "{""in"":22,""str"":{""pre"":0,""str"":""u_1""}}";
  "{""rconst"":{""body"":241,""name"":21,""type"":270,""univs"":{""poly"":{""cstrs"":[{""l"":1,""r"":3,""type"":""le""},{""l"":1,""r"":6,""type"":""le""}],""names"":[22,14]}}}}";
  "{""in"":23,""str"":{""pre"":0,""str"":""b""}}";
  "{""ie"":271,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""in"":24,""str"":{""pre"":0,""str"":""a""}}";
  "{""ie"":272,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":0,""ie"":273}";
  "{""bvar"":1,""ie"":274}";
  "{""ie"":275,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":276,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":277}";
  "{""bvar"":0,""ie"":278}";
  "{""app"":{""arg"":278,""fn"":277},""ie"":279}";
  "{""bvar"":1,""ie"":280}";
  "{""app"":{""arg"":280,""fn"":279},""ie"":281}";
  "{""forallE"":{""binderInfo"":""default"",""body"":281,""name"":23,""type"":276},""ie"":282}";
  "{""forallE"":{""binderInfo"":""default"",""body"":282,""name"":24,""type"":275},""ie"":283}";
  "{""in"":25,""str"":{""pre"":0,""str"":""a._@._internal._hyg.0""}}";
  "{""ie"":284,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":285,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":286,""sort"":0}";
  "{""ie"":287,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":288,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":289,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":289,""name"":25,""type"":288},""ie"":290}";
  "{""forallE"":{""binderInfo"":""default"",""body"":290,""name"":25,""type"":287},""ie"":291}";
  "{""in"":26,""str"":{""pre"":3,""str"":""[\""IndexProof\""]@0""}}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[{""body"":null,""name"":23,""type"":271},{""body"":null,""name"":24,""type"":272}],""arity"":2,""indices"":[273,274],""name"":""IndexProof.mk"",""type"":283}],""indices"":[{""body"":null,""name"":25,""type"":284},{""body"":null,""name"":25,""type"":285}],""kelim"":""any"",""name"":""IndexProof"",""projs"":[],""relevance"":""irrelevant"",""sort"":286,""type"":291}],""finite"":""bifinite"",""name"":26,""npars"":0,""params"":[],""univs"":{""poly"":{""cstrs"":[],""names"":[]}},""variance"":null}}";
  "{""ie"":292,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":293,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":294,""ind"":{""idx"":0,""name"":26,""us"":[]}}";
  "{""bvar"":1,""ie"":295}";
  "{""app"":{""arg"":295,""fn"":294},""ie"":296}";
  "{""bvar"":0,""ie"":297}";
  "{""app"":{""arg"":297,""fn"":296},""ie"":298}";
  "{""ie"":299,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":299,""name"":7,""relevance"":""irrelevant"",""type"":298},""ie"":300}";
  "{""forallE"":{""binderInfo"":""default"",""body"":300,""name"":25,""type"":293},""ie"":301}";
  "{""forallE"":{""binderInfo"":""default"",""body"":301,""name"":25,""type"":292},""ie"":302}";
  "{""ie"":303,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":304,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":305}";
  "{""bvar"":0,""ie"":306}";
  "{""app"":{""arg"":306,""fn"":305},""ie"":307}";
  "{""bvar"":1,""ie"":308}";
  "{""app"":{""arg"":308,""fn"":307},""ie"":309}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":26,""us"":[]},""ie"":310}";
  "{""bvar"":1,""ie"":311}";
  "{""app"":{""arg"":311,""fn"":310},""ie"":312}";
  "{""bvar"":0,""ie"":313}";
  "{""app"":{""arg"":313,""fn"":312},""ie"":314}";
  "{""app"":{""arg"":314,""fn"":309},""ie"":315}";
  "{""forallE"":{""binderInfo"":""default"",""body"":315,""name"":23,""type"":304},""ie"":316}";
  "{""forallE"":{""binderInfo"":""default"",""body"":316,""name"":24,""type"":303},""ie"":317}";
  "{""ie"":318,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":319,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":320,""ind"":{""idx"":0,""name"":26,""us"":[]}}";
  "{""bvar"":1,""ie"":321}";
  "{""app"":{""arg"":321,""fn"":320},""ie"":322}";
  "{""bvar"":0,""ie"":323}";
  "{""app"":{""arg"":323,""fn"":322},""ie"":324}";
  "{""ie"":325,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":326,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":327,""ind"":{""idx"":0,""name"":26,""us"":[]}}";
  "{""bvar"":1,""ie"":328}";
  "{""app"":{""arg"":328,""fn"":327},""ie"":329}";
  "{""bvar"":0,""ie"":330}";
  "{""app"":{""arg"":330,""fn"":329},""ie"":331}";
  "{""ie"":332,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":332,""name"":7,""relevance"":""irrelevant"",""type"":331},""ie"":333}";
  "{""forallE"":{""binderInfo"":""default"",""body"":333,""name"":25,""type"":326},""ie"":334}";
  "{""forallE"":{""binderInfo"":""default"",""body"":334,""name"":25,""type"":325},""ie"":335}";
  "{""ie"":336,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":337,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":338}";
  "{""bvar"":0,""ie"":339}";
  "{""app"":{""arg"":339,""fn"":338},""ie"":340}";
  "{""bvar"":1,""ie"":341}";
  "{""app"":{""arg"":341,""fn"":340},""ie"":342}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":26,""us"":[]},""ie"":343}";
  "{""bvar"":1,""ie"":344}";
  "{""app"":{""arg"":344,""fn"":343},""ie"":345}";
  "{""bvar"":0,""ie"":346}";
  "{""app"":{""arg"":346,""fn"":345},""ie"":347}";
  "{""app"":{""arg"":347,""fn"":342},""ie"":348}";
  "{""forallE"":{""binderInfo"":""default"",""body"":348,""name"":23,""type"":337},""ie"":349}";
  "{""forallE"":{""binderInfo"":""default"",""body"":349,""name"":24,""type"":336},""ie"":350}";
  "{""ie"":351,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""in"":27,""str"":{""pre"":0,""str"":""data""}}";
  "{""ie"":352,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":353}";
  "{""bvar"":1,""ie"":354}";
  "{""app"":{""arg"":354,""fn"":353},""ie"":355}";
  "{""bvar"":0,""ie"":356}";
  "{""app"":{""arg"":356,""fn"":355},""ie"":357}";
  "{""ie"":358,""lam"":{""binderInfo"":""default"",""body"":357,""name"":27,""type"":352}}";
  "{""ie"":359,""lam"":{""binderInfo"":""default"",""body"":358,""name"":24,""type"":351}}";
  "{""ie"":360,""lam"":{""binderInfo"":""default"",""body"":359,""name"":20,""type"":350}}";
  "{""ie"":361,""lam"":{""binderInfo"":""default"",""body"":360,""name"":6,""type"":335}}";
  "{""bvar"":4,""ie"":362}";
  "{""app"":{""arg"":362,""fn"":361},""ie"":363}";
  "{""bvar"":3,""ie"":364}";
  "{""app"":{""arg"":364,""fn"":363},""ie"":365}";
  "{""bvar"":1,""ie"":366}";
  "{""app"":{""arg"":366,""fn"":365},""ie"":367}";
  "{""bvar"":2,""ie"":368}";
  "{""app"":{""arg"":368,""fn"":367},""ie"":369}";
  "{""ie"":370,""lam"":{""binderInfo"":""default"",""body"":369,""name"":7,""relevance"":""irrelevant"",""type"":324}}";
  "{""ie"":371,""lam"":{""binderInfo"":""default"",""body"":370,""name"":25,""type"":319}}";
  "{""ie"":372,""lam"":{""binderInfo"":""default"",""body"":371,""name"":25,""type"":318}}";
  "{""ie"":373,""lam"":{""binderInfo"":""default"",""body"":372,""name"":20,""type"":317}}";
  "{""ie"":374,""lam"":{""binderInfo"":""default"",""body"":373,""name"":6,""type"":302}}";
  "{""in"":28,""str"":{""pre"":12,""str"":""[\""IndexProof\"",\""rec\""]@0""}}";
  "{""ie"":375,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":376,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":377,""ind"":{""idx"":0,""name"":26,""us"":[]}}";
  "{""bvar"":1,""ie"":378}";
  "{""app"":{""arg"":378,""fn"":377},""ie"":379}";
  "{""bvar"":0,""ie"":380}";
  "{""app"":{""arg"":380,""fn"":379},""ie"":381}";
  "{""ie"":382,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":382,""name"":7,""relevance"":""irrelevant"",""type"":381},""ie"":383}";
  "{""forallE"":{""binderInfo"":""default"",""body"":383,""name"":25,""type"":376},""ie"":384}";
  "{""forallE"":{""binderInfo"":""default"",""body"":384,""name"":25,""type"":375},""ie"":385}";
  "{""ie"":386,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":387,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""bvar"":2,""ie"":388}";
  "{""bvar"":0,""ie"":389}";
  "{""app"":{""arg"":389,""fn"":388},""ie"":390}";
  "{""bvar"":1,""ie"":391}";
  "{""app"":{""arg"":391,""fn"":390},""ie"":392}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":26,""us"":[]},""ie"":393}";
  "{""bvar"":1,""ie"":394}";
  "{""app"":{""arg"":394,""fn"":393},""ie"":395}";
  "{""bvar"":0,""ie"":396}";
  "{""app"":{""arg"":396,""fn"":395},""ie"":397}";
  "{""app"":{""arg"":397,""fn"":392},""ie"":398}";
  "{""forallE"":{""binderInfo"":""default"",""body"":398,""name"":23,""type"":387},""ie"":399}";
  "{""forallE"":{""binderInfo"":""default"",""body"":399,""name"":24,""type"":386},""ie"":400}";
  "{""ie"":401,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":402,""ind"":{""idx"":0,""name"":4,""us"":[]}}";
  "{""ie"":403,""ind"":{""idx"":0,""name"":26,""us"":[]}}";
  "{""bvar"":1,""ie"":404}";
  "{""app"":{""arg"":404,""fn"":403},""ie"":405}";
  "{""bvar"":0,""ie"":406}";
  "{""app"":{""arg"":406,""fn"":405},""ie"":407}";
  "{""bvar"":4,""ie"":408}";
  "{""bvar"":2,""ie"":409}";
  "{""app"":{""arg"":409,""fn"":408},""ie"":410}";
  "{""bvar"":1,""ie"":411}";
  "{""app"":{""arg"":411,""fn"":410},""ie"":412}";
  "{""bvar"":0,""ie"":413}";
  "{""app"":{""arg"":413,""fn"":412},""ie"":414}";
  "{""forallE"":{""binderInfo"":""default"",""body"":414,""name"":7,""relevance"":""irrelevant"",""type"":407},""ie"":415}";
  "{""forallE"":{""binderInfo"":""default"",""body"":415,""name"":25,""type"":402},""ie"":416}";
  "{""forallE"":{""binderInfo"":""default"",""body"":416,""name"":25,""type"":401},""ie"":417}";
  "{""forallE"":{""binderInfo"":""default"",""body"":417,""name"":20,""type"":400},""ie"":418}";
  "{""forallE"":{""binderInfo"":""default"",""body"":418,""name"":6,""type"":385},""ie"":419}";
  "{""rconst"":{""body"":374,""name"":28,""type"":419,""univs"":{""poly"":{""cstrs"":[{""l"":1,""r"":3,""type"":""le""}],""names"":[14]}}}}"
].

(** [quot_primitives] *)
Definition quot_primitives_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""bvar"":0,""ie"":0}";
  "{""in"":1,""str"":{""pre"":0,""str"":""α""}}";
  "{""in"":2,""num"":{""i"":0,""pre"":0}}";
  "{""il"":1,""param"":2}";
  "{""il"":2,""succ"":1}";
  "{""ie"":1,""sort"":2}";
  "{""in"":3,""str"":{""pre"":0,""str"":""a._@._internal._hyg.0""}}";
  "{""bvar"":0,""ie"":2}";
  "{""bvar"":2,""ie"":3}";
  "{""bvar"":1,""ie"":4}";
  "{""app"":{""arg"":4,""fn"":3},""ie"":5}";
  "{""bvar"":0,""ie"":6}";
  "{""app"":{""arg"":6,""fn"":5},""ie"":7}";
  "{""bvar"":0,""ie"":8}";
  "{""app"":{""arg"":8,""fn"":7},""ie"":9}";
  "{""forallE"":{""binderInfo"":""default"",""body"":9,""name"":3,""type"":2},""ie"":10}";
  "{""forallE"":{""binderInfo"":""default"",""body"":10,""name"":1,""type"":1},""ie"":11}";
  "{""bvar"":1,""ie"":12}";
  "{""ie"":13,""sort"":0}";
  "{""ie"":14,""sort"":2}";
  "{""bvar"":0,""ie"":15}";
  "{""bvar"":1,""ie"":16}";
  "{""ie"":17,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":17,""name"":3,""type"":16},""ie"":18}";
  "{""forallE"":{""binderInfo"":""default"",""body"":18,""name"":3,""type"":15},""ie"":19}";
  "{""forallE"":{""binderInfo"":""default"",""body"":19,""name"":1,""type"":14},""ie"":20}";
  "{""in"":4,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":5,""num"":{""i"":0,""pre"":4}}";
  "{""in"":6,""str"":{""pre"":5,""str"":""[\""Eq\""]@0""}}";
  "{""bvar"":0,""ie"":21}";
  "{""ie"":22,""sort"":2}";
  "{""in"":7,""str"":{""pre"":0,""str"":""u_1""}}";
  "{""il"":3,""succ"":0}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[],""arity"":0,""indices"":[0],""name"":""Eq.refl"",""type"":11}],""indices"":[{""body"":null,""name"":3,""type"":12}],""kelim"":""any"",""name"":""Eq"",""projs"":[],""relevance"":""irrelevant"",""sort"":13,""type"":20}],""finite"":""bifinite"",""name"":6,""npars"":2,""params"":[{""body"":null,""name"":3,""type"":21},{""body"":null,""name"":1,""type"":22}],""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""}],""names"":[7]}},""variance"":null}}";
  "{""in"":8,""num"":{""i"":1,""pre"":0}}";
  "{""il"":4,""param"":8}";
  "{""il"":5,""succ"":4}";
  "{""ie"":23,""sort"":5}";
  "{""bvar"":0,""ie"":24}";
  "{""in"":9,""str"":{""pre"":0,""str"":""motive""}}";
  "{""bvar"":1,""ie"":25}";
  "{""in"":10,""str"":{""pre"":0,""str"":""t""}}";
  "{""ie"":26,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":2,""ie"":27}";
  "{""app"":{""arg"":27,""fn"":26},""ie"":28}";
  "{""bvar"":1,""ie"":29}";
  "{""app"":{""arg"":29,""fn"":28},""ie"":30}";
  "{""bvar"":0,""ie"":31}";
  "{""app"":{""arg"":31,""fn"":30},""ie"":32}";
  "{""ie"":33,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":33,""name"":10,""relevance"":""irrelevant"",""type"":32},""ie"":34}";
  "{""forallE"":{""binderInfo"":""default"",""body"":34,""name"":3,""type"":25},""ie"":35}";
  "{""in"":11,""str"":{""pre"":0,""str"":""refl""}}";
  "{""bvar"":0,""ie"":36}";
  "{""bvar"":1,""ie"":37}";
  "{""app"":{""arg"":37,""fn"":36},""ie"":38}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":6,""us"":[4]},""ie"":39}";
  "{""bvar"":2,""ie"":40}";
  "{""app"":{""arg"":40,""fn"":39},""ie"":41}";
  "{""bvar"":1,""ie"":42}";
  "{""app"":{""arg"":42,""fn"":41},""ie"":43}";
  "{""app"":{""arg"":43,""fn"":38},""ie"":44}";
  "{""bvar"":3,""ie"":45}";
  "{""ie"":46,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":4,""ie"":47}";
  "{""app"":{""arg"":47,""fn"":46},""ie"":48}";
  "{""bvar"":3,""ie"":49}";
  "{""app"":{""arg"":49,""fn"":48},""ie"":50}";
  "{""bvar"":0,""ie"":51}";
  "{""app"":{""arg"":51,""fn"":50},""ie"":52}";
  "{""bvar"":5,""ie"":53}";
  "{""bvar"":4,""ie"":54}";
  "{""bvar"":5,""ie"":55}";
  "{""bvar"":1,""ie"":56}";
  "{""app"":{""arg"":56,""fn"":55},""ie"":57}";
  "{""bvar"":0,""ie"":58}";
  "{""app"":{""arg"":58,""fn"":57},""ie"":59}";
  "{""bvar"":1,""ie"":60}";
  "{""bvar"":0,""ie"":61}";
  "{""ie"":62,""sort"":5}";
  "{""bvar"":0,""ie"":63}";
  "{""bvar"":1,""ie"":64}";
  "{""ie"":65,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":2,""ie"":66}";
  "{""app"":{""arg"":66,""fn"":65},""ie"":67}";
  "{""bvar"":1,""ie"":68}";
  "{""app"":{""arg"":68,""fn"":67},""ie"":69}";
  "{""bvar"":0,""ie"":70}";
  "{""app"":{""arg"":70,""fn"":69},""ie"":71}";
  "{""ie"":72,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":72,""name"":10,""relevance"":""irrelevant"",""type"":71},""ie"":73}";
  "{""forallE"":{""binderInfo"":""default"",""body"":73,""name"":3,""type"":64},""ie"":74}";
  "{""bvar"":0,""ie"":75}";
  "{""bvar"":1,""ie"":76}";
  "{""app"":{""arg"":76,""fn"":75},""ie"":77}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":6,""us"":[4]},""ie"":78}";
  "{""bvar"":2,""ie"":79}";
  "{""app"":{""arg"":79,""fn"":78},""ie"":80}";
  "{""bvar"":1,""ie"":81}";
  "{""app"":{""arg"":81,""fn"":80},""ie"":82}";
  "{""app"":{""arg"":82,""fn"":77},""ie"":83}";
  "{""bvar"":0,""ie"":84}";
  "{""ie"":85,""lam"":{""binderInfo"":""default"",""body"":84,""name"":11,""type"":83}}";
  "{""ie"":86,""lam"":{""binderInfo"":""default"",""body"":85,""name"":9,""type"":74}}";
  "{""ie"":87,""lam"":{""binderInfo"":""default"",""body"":86,""name"":3,""type"":63}}";
  "{""ie"":88,""lam"":{""binderInfo"":""default"",""body"":87,""name"":1,""type"":62}}";
  "{""bvar"":5,""ie"":89}";
  "{""app"":{""arg"":89,""fn"":88},""ie"":90}";
  "{""bvar"":4,""ie"":91}";
  "{""app"":{""arg"":91,""fn"":90},""ie"":92}";
  "{""bvar"":3,""ie"":93}";
  "{""app"":{""arg"":93,""fn"":92},""ie"":94}";
  "{""bvar"":2,""ie"":95}";
  "{""app"":{""arg"":95,""fn"":94},""ie"":96}";
  "{""case"":{""branches"":[{""body"":96,""names"":[]}],""ind"":{""idx"":0,""name"":6},""npar"":2,""pred"":{""invert"":[60],""names"":[{""name"":0,""relevance"":""irrelevant""},{""name"":3}],""params"":[53,54],""return"":59,""us"":[4]},""relevance"":""relevant"",""scrut"":61},""ie"":97}";
  "{""ie"":98,""lam"":{""binderInfo"":""default"",""body"":97,""name"":10,""relevance"":""irrelevant"",""type"":52}}";
  "{""ie"":99,""lam"":{""binderInfo"":""default"",""body"":98,""name"":3,""type"":45}}";
  "{""ie"":100,""lam"":{""binderInfo"":""default"",""body"":99,""name"":11,""type"":44}}";
  "{""ie"":101,""lam"":{""binderInfo"":""default"",""body"":100,""name"":9,""type"":35}}";
  "{""ie"":102,""lam"":{""binderInfo"":""default"",""body"":101,""name"":3,""type"":24}}";
  "{""ie"":103,""lam"":{""binderInfo"":""default"",""body"":102,""name"":1,""type"":23}}";
  "{""in"":12,""str"":{""pre"":5,""str"":""Rec""}}";
  "{""in"":13,""str"":{""pre"":12,""str"":""[\""Eq\"",\""rec\""]@0""}}";
  "{""ie"":104,""sort"":5}";
  "{""bvar"":0,""ie"":105}";
  "{""bvar"":1,""ie"":106}";
  "{""ie"":107,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":2,""ie"":108}";
  "{""app"":{""arg"":108,""fn"":107},""ie"":109}";
  "{""bvar"":1,""ie"":110}";
  "{""app"":{""arg"":110,""fn"":109},""ie"":111}";
  "{""bvar"":0,""ie"":112}";
  "{""app"":{""arg"":112,""fn"":111},""ie"":113}";
  "{""ie"":114,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":114,""name"":10,""relevance"":""irrelevant"",""type"":113},""ie"":115}";
  "{""forallE"":{""binderInfo"":""default"",""body"":115,""name"":3,""type"":106},""ie"":116}";
  "{""bvar"":0,""ie"":117}";
  "{""bvar"":1,""ie"":118}";
  "{""app"":{""arg"":118,""fn"":117},""ie"":119}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":6,""us"":[4]},""ie"":120}";
  "{""bvar"":2,""ie"":121}";
  "{""app"":{""arg"":121,""fn"":120},""ie"":122}";
  "{""bvar"":1,""ie"":123}";
  "{""app"":{""arg"":123,""fn"":122},""ie"":124}";
  "{""app"":{""arg"":124,""fn"":119},""ie"":125}";
  "{""bvar"":3,""ie"":126}";
  "{""ie"":127,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":4,""ie"":128}";
  "{""app"":{""arg"":128,""fn"":127},""ie"":129}";
  "{""bvar"":3,""ie"":130}";
  "{""app"":{""arg"":130,""fn"":129},""ie"":131}";
  "{""bvar"":0,""ie"":132}";
  "{""app"":{""arg"":132,""fn"":131},""ie"":133}";
  "{""bvar"":3,""ie"":134}";
  "{""bvar"":1,""ie"":135}";
  "{""app"":{""arg"":135,""fn"":134},""ie"":136}";
  "{""bvar"":0,""ie"":137}";
  "{""app"":{""arg"":137,""fn"":136},""ie"":138}";
  "{""forallE"":{""binderInfo"":""default"",""body"":138,""name"":10,""relevance"":""irrelevant"",""type"":133},""ie"":139}";
  "{""forallE"":{""binderInfo"":""default"",""body"":139,""name"":3,""type"":126},""ie"":140}";
  "{""forallE"":{""binderInfo"":""default"",""body"":140,""name"":11,""type"":125},""ie"":141}";
  "{""forallE"":{""binderInfo"":""default"",""body"":141,""name"":9,""type"":116},""ie"":142}";
  "{""forallE"":{""binderInfo"":""default"",""body"":142,""name"":3,""type"":105},""ie"":143}";
  "{""forallE"":{""binderInfo"":""default"",""body"":143,""name"":1,""type"":104},""ie"":144}";
  "{""in"":14,""str"":{""pre"":0,""str"":""u""}}";
  "{""rconst"":{""body"":103,""name"":13,""type"":144,""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""},{""l"":3,""r"":4,""type"":""le""}],""names"":[14,7]}}}}";
  "{""in"":15,""str"":{""pre"":0,""str"":""a""}}";
  "{""bvar"":1,""ie"":145}";
  "{""ie"":146,""sort"":2}";
  "{""in"":16,""str"":{""pre"":0,""str"":""r""}}";
  "{""bvar"":0,""ie"":147}";
  "{""in"":17,""str"":{""pre"":0,""str"":""b""}}";
  "{""bvar"":1,""ie"":148}";
  "{""ie"":149,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":149,""name"":17,""type"":148},""ie"":150}";
  "{""forallE"":{""binderInfo"":""default"",""body"":150,""name"":15,""type"":147},""ie"":151}";
  "{""bvar"":1,""ie"":152}";
  "{""bvar"":3,""ie"":153}";
  "{""bvar"":2,""ie"":154}";
  "{""app"":{""arg"":154,""fn"":153},""ie"":155}";
  "{""bvar"":1,""ie"":156}";
  "{""app"":{""arg"":156,""fn"":155},""ie"":157}";
  "{""forallE"":{""binderInfo"":""default"",""body"":157,""name"":15,""type"":152},""ie"":158}";
  "{""forallE"":{""binderInfo"":""default"",""body"":158,""name"":16,""type"":151},""ie"":159}";
  "{""forallE"":{""binderInfo"":""default"",""body"":159,""name"":1,""type"":146},""ie"":160}";
  "{""ie"":161,""sort"":2}";
  "{""ie"":162,""sort"":2}";
  "{""bvar"":0,""ie"":163}";
  "{""bvar"":1,""ie"":164}";
  "{""ie"":165,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":165,""name"":17,""type"":164},""ie"":166}";
  "{""forallE"":{""binderInfo"":""default"",""body"":166,""name"":15,""type"":163},""ie"":167}";
  "{""ie"":168,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":168,""name"":16,""type"":167},""ie"":169}";
  "{""forallE"":{""binderInfo"":""default"",""body"":169,""name"":1,""type"":162},""ie"":170}";
  "{""in"":18,""str"":{""pre"":5,""str"":""[\""Quot\""]@0""}}";
  "{""bvar"":0,""ie"":171}";
  "{""bvar"":1,""ie"":172}";
  "{""ie"":173,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":173,""name"":17,""type"":172},""ie"":174}";
  "{""forallE"":{""binderInfo"":""default"",""body"":174,""name"":15,""type"":171},""ie"":175}";
  "{""ie"":176,""sort"":2}";
  "{""rinductive"":{""bodies"":[{""ctors"":[{""args"":[{""body"":null,""name"":15,""type"":145}],""arity"":1,""indices"":[],""name"":""Quot.mk"",""type"":160}],""indices"":[],""kelim"":""any"",""name"":""Quot"",""projs"":[],""sort"":161,""type"":170}],""finite"":""bifinite"",""name"":18,""npars"":2,""params"":[{""body"":null,""name"":16,""type"":175},{""body"":null,""name"":1,""type"":176}],""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""}],""names"":[14]}},""variance"":null}}";
  "{""ie"":177,""sort"":2}";
  "{""bvar"":0,""ie"":178}";
  "{""bvar"":1,""ie"":179}";
  "{""ie"":180,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":180,""name"":17,""type"":179},""ie"":181}";
  "{""forallE"":{""binderInfo"":""default"",""body"":181,""name"":15,""type"":178},""ie"":182}";
  "{""ie"":183,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":1,""ie"":184}";
  "{""app"":{""arg"":184,""fn"":183},""ie"":185}";
  "{""bvar"":0,""ie"":186}";
  "{""app"":{""arg"":186,""fn"":185},""ie"":187}";
  "{""ie"":188,""lam"":{""binderInfo"":""default"",""body"":187,""name"":16,""type"":182}}";
  "{""ie"":189,""lam"":{""binderInfo"":""default"",""body"":188,""name"":1,""type"":177}}";
  "{""in"":19,""str"":{""pre"":0,""str"":""LeanDirectQuotSignatures""}}";
  "{""in"":20,""num"":{""i"":0,""pre"":19}}";
  "{""in"":21,""str"":{""pre"":20,""str"":""[\""Quot\""]@0""}}";
  "{""ie"":190,""sort"":2}";
  "{""bvar"":0,""ie"":191}";
  "{""bvar"":1,""ie"":192}";
  "{""ie"":193,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":193,""name"":3,""type"":192},""ie"":194}";
  "{""forallE"":{""binderInfo"":""default"",""body"":194,""name"":3,""type"":191},""ie"":195}";
  "{""ie"":196,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":196,""name"":16,""type"":195},""ie"":197}";
  "{""forallE"":{""binderInfo"":""default"",""body"":197,""name"":1,""type"":190},""ie"":198}";
  "{""rconst"":{""body"":189,""name"":21,""type"":198,""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""}],""names"":[14]}}}}";
  "{""ie"":199,""sort"":2}";
  "{""bvar"":0,""ie"":200}";
  "{""bvar"":1,""ie"":201}";
  "{""ie"":202,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":202,""name"":17,""type"":201},""ie"":203}";
  "{""forallE"":{""binderInfo"":""default"",""body"":203,""name"":15,""type"":200},""ie"":204}";
  "{""bvar"":1,""ie"":205}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":18,""us"":[1]},""ie"":206}";
  "{""bvar"":2,""ie"":207}";
  "{""app"":{""arg"":207,""fn"":206},""ie"":208}";
  "{""bvar"":1,""ie"":209}";
  "{""app"":{""arg"":209,""fn"":208},""ie"":210}";
  "{""bvar"":0,""ie"":211}";
  "{""app"":{""arg"":211,""fn"":210},""ie"":212}";
  "{""ie"":213,""lam"":{""binderInfo"":""default"",""body"":212,""name"":15,""type"":205}}";
  "{""ie"":214,""lam"":{""binderInfo"":""default"",""body"":213,""name"":16,""type"":204}}";
  "{""ie"":215,""lam"":{""binderInfo"":""default"",""body"":214,""name"":1,""type"":199}}";
  "{""in"":22,""str"":{""pre"":20,""str"":""[\""Quot\"",\""mk\""]@0""}}";
  "{""ie"":216,""sort"":2}";
  "{""bvar"":0,""ie"":217}";
  "{""bvar"":1,""ie"":218}";
  "{""ie"":219,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":219,""name"":3,""type"":218},""ie"":220}";
  "{""forallE"":{""binderInfo"":""default"",""body"":220,""name"":3,""type"":217},""ie"":221}";
  "{""bvar"":1,""ie"":222}";
  "{""ie"":223,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":2,""ie"":224}";
  "{""app"":{""arg"":224,""fn"":223},""ie"":225}";
  "{""bvar"":1,""ie"":226}";
  "{""app"":{""arg"":226,""fn"":225},""ie"":227}";
  "{""forallE"":{""binderInfo"":""default"",""body"":227,""name"":15,""type"":222},""ie"":228}";
  "{""forallE"":{""binderInfo"":""default"",""body"":228,""name"":16,""type"":221},""ie"":229}";
  "{""forallE"":{""binderInfo"":""default"",""body"":229,""name"":1,""type"":216},""ie"":230}";
  "{""rconst"":{""body"":215,""name"":22,""type"":230,""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""}],""names"":[14]}}}}";
  "{""ie"":231,""sort"":2}";
  "{""bvar"":0,""ie"":232}";
  "{""bvar"":1,""ie"":233}";
  "{""ie"":234,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":234,""name"":17,""type"":233},""ie"":235}";
  "{""forallE"":{""binderInfo"":""default"",""body"":235,""name"":15,""type"":232},""ie"":236}";
  "{""in"":23,""str"":{""pre"":0,""str"":""β""}}";
  "{""ie"":237,""sort"":5}";
  "{""in"":24,""str"":{""pre"":0,""str"":""f""}}";
  "{""bvar"":2,""ie"":238}";
  "{""bvar"":1,""ie"":239}";
  "{""forallE"":{""binderInfo"":""default"",""body"":239,""name"":15,""type"":238},""ie"":240}";
  "{""in"":25,""str"":{""pre"":0,""str"":""respect""}}";
  "{""bvar"":3,""ie"":241}";
  "{""bvar"":4,""ie"":242}";
  "{""in"":26,""str"":{""pre"":0,""str"":""h""}}";
  "{""bvar"":4,""ie"":243}";
  "{""bvar"":1,""ie"":244}";
  "{""app"":{""arg"":244,""fn"":243},""ie"":245}";
  "{""bvar"":0,""ie"":246}";
  "{""app"":{""arg"":246,""fn"":245},""ie"":247}";
  "{""ie"":248,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":4,""ie"":249}";
  "{""app"":{""arg"":249,""fn"":248},""ie"":250}";
  "{""bvar"":3,""ie"":251}";
  "{""bvar"":2,""ie"":252}";
  "{""app"":{""arg"":252,""fn"":251},""ie"":253}";
  "{""app"":{""arg"":253,""fn"":250},""ie"":254}";
  "{""bvar"":3,""ie"":255}";
  "{""bvar"":1,""ie"":256}";
  "{""app"":{""arg"":256,""fn"":255},""ie"":257}";
  "{""app"":{""arg"":257,""fn"":254},""ie"":258}";
  "{""forallE"":{""binderInfo"":""default"",""body"":258,""name"":26,""relevance"":""irrelevant"",""type"":247},""ie"":259}";
  "{""forallE"":{""binderInfo"":""default"",""body"":259,""name"":17,""type"":242},""ie"":260}";
  "{""forallE"":{""binderInfo"":""default"",""body"":260,""name"":15,""type"":241},""ie"":261}";
  "{""in"":27,""str"":{""pre"":0,""str"":""q""}}";
  "{""ie"":262,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":4,""ie"":263}";
  "{""app"":{""arg"":263,""fn"":262},""ie"":264}";
  "{""bvar"":3,""ie"":265}";
  "{""app"":{""arg"":265,""fn"":264},""ie"":266}";
  "{""bvar"":5,""ie"":267}";
  "{""bvar"":4,""ie"":268}";
  "{""bvar"":4,""ie"":269}";
  "{""bvar"":0,""ie"":270}";
  "{""bvar"":3,""ie"":271}";
  "{""bvar"":0,""ie"":272}";
  "{""app"":{""arg"":272,""fn"":271},""ie"":273}";
  "{""case"":{""branches"":[{""body"":273,""names"":[{""name"":15}]}],""ind"":{""idx"":0,""name"":18},""npar"":2,""pred"":{""invert"":[],""names"":[{""name"":27}],""params"":[267,268],""return"":269,""us"":[1]},""relevance"":""relevant"",""scrut"":270},""ie"":274}";
  "{""ie"":275,""lam"":{""binderInfo"":""default"",""body"":274,""name"":27,""type"":266}}";
  "{""ie"":276,""lam"":{""binderInfo"":""default"",""body"":275,""name"":25,""relevance"":""irrelevant"",""type"":261}}";
  "{""ie"":277,""lam"":{""binderInfo"":""default"",""body"":276,""name"":24,""type"":240}}";
  "{""ie"":278,""lam"":{""binderInfo"":""default"",""body"":277,""name"":23,""type"":237}}";
  "{""ie"":279,""lam"":{""binderInfo"":""default"",""body"":278,""name"":16,""type"":236}}";
  "{""ie"":280,""lam"":{""binderInfo"":""default"",""body"":279,""name"":1,""type"":231}}";
  "{""in"":28,""str"":{""pre"":5,""str"":""[\""Quot\"",\""lift\""]@0""}}";
  "{""ie"":281,""sort"":2}";
  "{""bvar"":0,""ie"":282}";
  "{""bvar"":1,""ie"":283}";
  "{""ie"":284,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":284,""name"":17,""type"":283},""ie"":285}";
  "{""forallE"":{""binderInfo"":""default"",""body"":285,""name"":15,""type"":282},""ie"":286}";
  "{""ie"":287,""sort"":5}";
  "{""bvar"":2,""ie"":288}";
  "{""bvar"":1,""ie"":289}";
  "{""forallE"":{""binderInfo"":""default"",""body"":289,""name"":15,""type"":288},""ie"":290}";
  "{""bvar"":3,""ie"":291}";
  "{""bvar"":4,""ie"":292}";
  "{""bvar"":4,""ie"":293}";
  "{""bvar"":1,""ie"":294}";
  "{""app"":{""arg"":294,""fn"":293},""ie"":295}";
  "{""bvar"":0,""ie"":296}";
  "{""app"":{""arg"":296,""fn"":295},""ie"":297}";
  "{""ie"":298,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":4,""ie"":299}";
  "{""app"":{""arg"":299,""fn"":298},""ie"":300}";
  "{""bvar"":3,""ie"":301}";
  "{""bvar"":2,""ie"":302}";
  "{""app"":{""arg"":302,""fn"":301},""ie"":303}";
  "{""app"":{""arg"":303,""fn"":300},""ie"":304}";
  "{""bvar"":3,""ie"":305}";
  "{""bvar"":1,""ie"":306}";
  "{""app"":{""arg"":306,""fn"":305},""ie"":307}";
  "{""app"":{""arg"":307,""fn"":304},""ie"":308}";
  "{""forallE"":{""binderInfo"":""default"",""body"":308,""name"":26,""relevance"":""irrelevant"",""type"":297},""ie"":309}";
  "{""forallE"":{""binderInfo"":""default"",""body"":309,""name"":17,""type"":292},""ie"":310}";
  "{""forallE"":{""binderInfo"":""default"",""body"":310,""name"":15,""type"":291},""ie"":311}";
  "{""ie"":312,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":4,""ie"":313}";
  "{""app"":{""arg"":313,""fn"":312},""ie"":314}";
  "{""bvar"":3,""ie"":315}";
  "{""app"":{""arg"":315,""fn"":314},""ie"":316}";
  "{""bvar"":3,""ie"":317}";
  "{""forallE"":{""binderInfo"":""default"",""body"":317,""name"":27,""type"":316},""ie"":318}";
  "{""forallE"":{""binderInfo"":""default"",""body"":318,""name"":25,""relevance"":""irrelevant"",""type"":311},""ie"":319}";
  "{""forallE"":{""binderInfo"":""default"",""body"":319,""name"":24,""type"":290},""ie"":320}";
  "{""forallE"":{""binderInfo"":""default"",""body"":320,""name"":23,""type"":287},""ie"":321}";
  "{""forallE"":{""binderInfo"":""default"",""body"":321,""name"":16,""type"":286},""ie"":322}";
  "{""forallE"":{""binderInfo"":""default"",""body"":322,""name"":1,""type"":281},""ie"":323}";
  "{""in"":29,""str"":{""pre"":0,""str"":""v""}}";
  "{""rconst"":{""body"":280,""name"":28,""type"":323,""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""},{""l"":3,""r"":4,""type"":""le""}],""names"":[14,29]}}}}";
  "{""const"":{""name"":28,""us"":[1,4]},""ie"":324}";
  "{""in"":30,""str"":{""pre"":20,""str"":""[\""Quot\"",\""lift\""]@0""}}";
  "{""ie"":325,""sort"":2}";
  "{""bvar"":0,""ie"":326}";
  "{""bvar"":1,""ie"":327}";
  "{""ie"":328,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":328,""name"":3,""type"":327},""ie"":329}";
  "{""forallE"":{""binderInfo"":""default"",""body"":329,""name"":3,""type"":326},""ie"":330}";
  "{""ie"":331,""sort"":5}";
  "{""bvar"":2,""ie"":332}";
  "{""bvar"":1,""ie"":333}";
  "{""forallE"":{""binderInfo"":""default"",""body"":333,""name"":15,""type"":332},""ie"":334}";
  "{""bvar"":3,""ie"":335}";
  "{""bvar"":4,""ie"":336}";
  "{""bvar"":4,""ie"":337}";
  "{""bvar"":1,""ie"":338}";
  "{""app"":{""arg"":338,""fn"":337},""ie"":339}";
  "{""bvar"":0,""ie"":340}";
  "{""app"":{""arg"":340,""fn"":339},""ie"":341}";
  "{""ie"":342,""ind"":{""idx"":0,""name"":6,""us"":[4]}}";
  "{""bvar"":4,""ie"":343}";
  "{""app"":{""arg"":343,""fn"":342},""ie"":344}";
  "{""bvar"":3,""ie"":345}";
  "{""bvar"":2,""ie"":346}";
  "{""app"":{""arg"":346,""fn"":345},""ie"":347}";
  "{""app"":{""arg"":347,""fn"":344},""ie"":348}";
  "{""bvar"":3,""ie"":349}";
  "{""bvar"":1,""ie"":350}";
  "{""app"":{""arg"":350,""fn"":349},""ie"":351}";
  "{""app"":{""arg"":351,""fn"":348},""ie"":352}";
  "{""forallE"":{""binderInfo"":""default"",""body"":352,""name"":15,""relevance"":""irrelevant"",""type"":341},""ie"":353}";
  "{""forallE"":{""binderInfo"":""default"",""body"":353,""name"":17,""type"":336},""ie"":354}";
  "{""forallE"":{""binderInfo"":""default"",""body"":354,""name"":15,""type"":335},""ie"":355}";
  "{""ie"":356,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":4,""ie"":357}";
  "{""app"":{""arg"":357,""fn"":356},""ie"":358}";
  "{""bvar"":3,""ie"":359}";
  "{""app"":{""arg"":359,""fn"":358},""ie"":360}";
  "{""bvar"":3,""ie"":361}";
  "{""forallE"":{""binderInfo"":""default"",""body"":361,""name"":15,""type"":360},""ie"":362}";
  "{""forallE"":{""binderInfo"":""default"",""body"":362,""name"":15,""relevance"":""irrelevant"",""type"":355},""ie"":363}";
  "{""forallE"":{""binderInfo"":""default"",""body"":363,""name"":24,""type"":334},""ie"":364}";
  "{""forallE"":{""binderInfo"":""default"",""body"":364,""name"":23,""type"":331},""ie"":365}";
  "{""forallE"":{""binderInfo"":""default"",""body"":365,""name"":16,""type"":330},""ie"":366}";
  "{""forallE"":{""binderInfo"":""default"",""body"":366,""name"":1,""type"":325},""ie"":367}";
  "{""rconst"":{""body"":324,""name"":30,""type"":367,""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""},{""l"":3,""r"":4,""type"":""le""}],""names"":[14,29]}}}}";
  "{""ie"":368,""sort"":2}";
  "{""bvar"":0,""ie"":369}";
  "{""bvar"":1,""ie"":370}";
  "{""ie"":371,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":371,""name"":17,""type"":370},""ie"":372}";
  "{""forallE"":{""binderInfo"":""default"",""body"":372,""name"":15,""type"":369},""ie"":373}";
  "{""ie"":374,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":1,""ie"":375}";
  "{""app"":{""arg"":375,""fn"":374},""ie"":376}";
  "{""bvar"":0,""ie"":377}";
  "{""app"":{""arg"":377,""fn"":376},""ie"":378}";
  "{""ie"":379,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":379,""name"":27,""type"":378},""ie"":380}";
  "{""in"":31,""str"":{""pre"":0,""str"":""mk""}}";
  "{""bvar"":2,""ie"":381}";
  "{""bvar"":1,""ie"":382}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":18,""us"":[1]},""ie"":383}";
  "{""bvar"":3,""ie"":384}";
  "{""app"":{""arg"":384,""fn"":383},""ie"":385}";
  "{""bvar"":2,""ie"":386}";
  "{""app"":{""arg"":386,""fn"":385},""ie"":387}";
  "{""bvar"":0,""ie"":388}";
  "{""app"":{""arg"":388,""fn"":387},""ie"":389}";
  "{""app"":{""arg"":389,""fn"":382},""ie"":390}";
  "{""forallE"":{""binderInfo"":""default"",""body"":390,""name"":15,""type"":381},""ie"":391}";
  "{""ie"":392,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":3,""ie"":393}";
  "{""app"":{""arg"":393,""fn"":392},""ie"":394}";
  "{""bvar"":2,""ie"":395}";
  "{""app"":{""arg"":395,""fn"":394},""ie"":396}";
  "{""bvar"":4,""ie"":397}";
  "{""bvar"":3,""ie"":398}";
  "{""bvar"":3,""ie"":399}";
  "{""bvar"":0,""ie"":400}";
  "{""app"":{""arg"":400,""fn"":399},""ie"":401}";
  "{""bvar"":0,""ie"":402}";
  "{""bvar"":2,""ie"":403}";
  "{""bvar"":0,""ie"":404}";
  "{""app"":{""arg"":404,""fn"":403},""ie"":405}";
  "{""case"":{""branches"":[{""body"":405,""names"":[{""name"":15}]}],""ind"":{""idx"":0,""name"":18},""npar"":2,""pred"":{""invert"":[],""names"":[{""name"":27}],""params"":[397,398],""return"":401,""us"":[1]},""relevance"":""irrelevant"",""scrut"":402},""ie"":406}";
  "{""ie"":407,""lam"":{""binderInfo"":""default"",""body"":406,""name"":27,""type"":396}}";
  "{""ie"":408,""lam"":{""binderInfo"":""default"",""body"":407,""name"":31,""relevance"":""irrelevant"",""type"":391}}";
  "{""ie"":409,""lam"":{""binderInfo"":""default"",""body"":408,""name"":23,""type"":380}}";
  "{""ie"":410,""lam"":{""binderInfo"":""default"",""body"":409,""name"":16,""type"":373}}";
  "{""ie"":411,""lam"":{""binderInfo"":""default"",""body"":410,""name"":1,""type"":368}}";
  "{""in"":32,""str"":{""pre"":5,""str"":""[\""Quot\"",\""ind\""]@0""}}";
  "{""ie"":412,""sort"":2}";
  "{""bvar"":0,""ie"":413}";
  "{""bvar"":1,""ie"":414}";
  "{""ie"":415,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":415,""name"":17,""type"":414},""ie"":416}";
  "{""forallE"":{""binderInfo"":""default"",""body"":416,""name"":15,""type"":413},""ie"":417}";
  "{""ie"":418,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":1,""ie"":419}";
  "{""app"":{""arg"":419,""fn"":418},""ie"":420}";
  "{""bvar"":0,""ie"":421}";
  "{""app"":{""arg"":421,""fn"":420},""ie"":422}";
  "{""ie"":423,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":423,""name"":27,""type"":422},""ie"":424}";
  "{""bvar"":2,""ie"":425}";
  "{""bvar"":1,""ie"":426}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":18,""us"":[1]},""ie"":427}";
  "{""bvar"":3,""ie"":428}";
  "{""app"":{""arg"":428,""fn"":427},""ie"":429}";
  "{""bvar"":2,""ie"":430}";
  "{""app"":{""arg"":430,""fn"":429},""ie"":431}";
  "{""bvar"":0,""ie"":432}";
  "{""app"":{""arg"":432,""fn"":431},""ie"":433}";
  "{""app"":{""arg"":433,""fn"":426},""ie"":434}";
  "{""forallE"":{""binderInfo"":""default"",""body"":434,""name"":15,""type"":425},""ie"":435}";
  "{""ie"":436,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":3,""ie"":437}";
  "{""app"":{""arg"":437,""fn"":436},""ie"":438}";
  "{""bvar"":2,""ie"":439}";
  "{""app"":{""arg"":439,""fn"":438},""ie"":440}";
  "{""bvar"":2,""ie"":441}";
  "{""bvar"":0,""ie"":442}";
  "{""app"":{""arg"":442,""fn"":441},""ie"":443}";
  "{""forallE"":{""binderInfo"":""default"",""body"":443,""name"":27,""type"":440},""ie"":444}";
  "{""forallE"":{""binderInfo"":""default"",""body"":444,""name"":31,""relevance"":""irrelevant"",""type"":435},""ie"":445}";
  "{""forallE"":{""binderInfo"":""default"",""body"":445,""name"":23,""type"":424},""ie"":446}";
  "{""forallE"":{""binderInfo"":""default"",""body"":446,""name"":16,""type"":417},""ie"":447}";
  "{""forallE"":{""binderInfo"":""default"",""body"":447,""name"":1,""type"":412},""ie"":448}";
  "{""rconst"":{""body"":411,""name"":32,""relevance"":""irrelevant"",""type"":448,""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""}],""names"":[14]}}}}";
  "{""const"":{""name"":32,""us"":[1]},""ie"":449}";
  "{""in"":33,""str"":{""pre"":20,""str"":""[\""Quot\"",\""ind\""]@0""}}";
  "{""ie"":450,""sort"":2}";
  "{""bvar"":0,""ie"":451}";
  "{""bvar"":1,""ie"":452}";
  "{""ie"":453,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":453,""name"":3,""type"":452},""ie"":454}";
  "{""forallE"":{""binderInfo"":""default"",""body"":454,""name"":3,""type"":451},""ie"":455}";
  "{""ie"":456,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":1,""ie"":457}";
  "{""app"":{""arg"":457,""fn"":456},""ie"":458}";
  "{""bvar"":0,""ie"":459}";
  "{""app"":{""arg"":459,""fn"":458},""ie"":460}";
  "{""ie"":461,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":461,""name"":15,""type"":460},""ie"":462}";
  "{""bvar"":2,""ie"":463}";
  "{""bvar"":1,""ie"":464}";
  "{""construct"":{""cidx"":0,""idx"":0,""name"":18,""us"":[1]},""ie"":465}";
  "{""bvar"":3,""ie"":466}";
  "{""app"":{""arg"":466,""fn"":465},""ie"":467}";
  "{""bvar"":2,""ie"":468}";
  "{""app"":{""arg"":468,""fn"":467},""ie"":469}";
  "{""bvar"":0,""ie"":470}";
  "{""app"":{""arg"":470,""fn"":469},""ie"":471}";
  "{""app"":{""arg"":471,""fn"":464},""ie"":472}";
  "{""forallE"":{""binderInfo"":""default"",""body"":472,""name"":15,""type"":463},""ie"":473}";
  "{""ie"":474,""ind"":{""idx"":0,""name"":18,""us"":[1]}}";
  "{""bvar"":3,""ie"":475}";
  "{""app"":{""arg"":475,""fn"":474},""ie"":476}";
  "{""bvar"":2,""ie"":477}";
  "{""app"":{""arg"":477,""fn"":476},""ie"":478}";
  "{""bvar"":2,""ie"":479}";
  "{""bvar"":0,""ie"":480}";
  "{""app"":{""arg"":480,""fn"":479},""ie"":481}";
  "{""forallE"":{""binderInfo"":""default"",""body"":481,""name"":27,""type"":478},""ie"":482}";
  "{""forallE"":{""binderInfo"":""default"",""body"":482,""name"":31,""relevance"":""irrelevant"",""type"":473},""ie"":483}";
  "{""forallE"":{""binderInfo"":""default"",""body"":483,""name"":23,""type"":462},""ie"":484}";
  "{""forallE"":{""binderInfo"":""default"",""body"":484,""name"":16,""type"":455},""ie"":485}";
  "{""forallE"":{""binderInfo"":""default"",""body"":485,""name"":1,""type"":450},""ie"":486}";
  "{""rconst"":{""body"":449,""name"":33,""relevance"":""irrelevant"",""type"":486,""univs"":{""poly"":{""cstrs"":[{""l"":3,""r"":1,""type"":""le""}],""names"":[14]}}}}"
].

(** [imax_mask] *)
Definition imax_mask_out : list string := [
  "{""meta"":{""exporter"":{""name"":""rocq4all-export"",""version"":""1.0.0""},""format"":{""dialect"":{""name"":""rocq4all"",""version"":""1""},""version"":""3.1.0""},""rocq"":{""version"":""9.4""}}}";
  "{""univs"":{""cstrs"":[],""levels"":[]}}";
  "{""retro"":{""array"":null,""float"":null,""int"":null,""string"":null}}";
  "{""in"":1,""str"":{""pre"":0,""str"":""LeanDirect""}}";
  "{""in"":2,""num"":{""i"":0,""pre"":1}}";
  "{""in"":3,""str"":{""pre"":2,""str"":""[\""c\""]@0""}}";
  "{""in"":4,""num"":{""i"":0,""pre"":0}}";
  "{""il"":1,""param"":4}";
  "{""il"":2,""succ"":1}";
  "{""in"":5,""num"":{""i"":1,""pre"":0}}";
  "{""il"":3,""param"":5}";
  "{""il"":4,""succ"":3}";
  "{""il"":5,""max"":[2,4]}";
  "{""ie"":0,""sort"":5}";
  "{""in"":6,""str"":{""pre"":0,""str"":""u""}}";
  "{""in"":7,""str"":{""pre"":0,""str"":""v""}}";
  "{""il"":6,""succ"":0}";
  "{""rconst"":{""body"":null,""name"":3,""type"":0,""univs"":{""poly"":{""cstrs"":[{""l"":6,""r"":1,""type"":""le""},{""l"":6,""r"":3,""type"":""le""}],""names"":[6,7]}}}}";
  "{""in"":8,""str"":{""pre"":2,""str"":""[\""c\""]@2""}}";
  "{""ie"":1,""sort"":0}";
  "{""rconst"":{""body"":null,""name"":8,""type"":1,""univs"":{""poly"":{""cstrs"":[{""l"":6,""r"":1,""type"":""le""}],""names"":[6]}}}}";
  "{""in"":9,""str"":{""pre"":2,""str"":""[\""d\""]@0""}}";
  "{""const"":{""name"":8,""us"":[6]},""ie"":2}";
  "{""rconst"":{""body"":null,""name"":9,""relevance"":""irrelevant"",""type"":2,""univs"":{""poly"":{""cstrs"":[],""names"":[]}}}}"
].

(** [imax_mask.ndjson] *)
Definition imax_mask_lean : list string := [
  "{""meta"": {""exporter"": {""name"": ""lean4export"", ""version"": ""3.1.0""}, ""format"": {""version"": ""3.1.0""}, ""lean"": {""githash"": ""5045d0056413266e57c625dcd7c365b10e377c52"", ""version"": ""4.34.1""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""c""}}";
  "{""in"": 2, ""str"": {""pre"": 0, ""str"": ""u""}}";
  "{""in"": 3, ""str"": {""pre"": 0, ""str"": ""v""}}";
  "{""in"": 4, ""str"": {""pre"": 0, ""str"": ""d""}}";
  "{""il"": 1, ""param"": 2}";
  "{""il"": 2, ""param"": 3}";
  "{""il"": 3, ""imax"": [1, 2]}";
  "{""il"": 4, ""succ"": 0}";
  "{""ie"": 0, ""sort"": 3}";
  "{""ie"": 1, ""const"": {""name"": 1, ""us"": [4, 0]}}";
  "{""axiom"": {""name"": 1, ""levelParams"": [2, 3], ""type"": 0, ""isUnsafe"": false}}";
  "{""axiom"": {""name"": 4, ""levelParams"": [], ""type"": 1, ""isUnsafe"": false}}"
].

(** ** The round trip *)

Definition fixture_env (out : list string) : option global_env := option_map norm_template (parse_env (unlines out)).

Definition lean_decls (ls : list string) : list xdecl :=
  match parse_lean (unlines ls) with
  | Some f => match resolve f with IOk ds => ds | _ => [] end
  | None => []
  end.

(** The check of the pipeline ([DialectSpec.validate_d lean_spec]): the
    read-back of the checked environment prints as the normal form of the
    export. *)
Definition roundtrip_env (Σ : option global_env) (lean : list string) : bool :=
  match parse_lean (unlines lean), Σ with
  | Some f, Some Σ =>
    match back_lean f Σ with
    | Some g => String.eqb (print_lean g) (print_lean (norm_lean f))
    | None => false
    end
  | _, _ => false
  end.

Definition roundtrip_ok (out lean : list string) : bool := roundtrip_env (parse_env (unlines out)) lean.

Definition fixtures : list (list string * list string) :=
  [(ctor_param_conv_out, ctor_param_conv_lean); (universes12_out, universes12_lean); (axiom_out, axiom_lean);
   (letE_out, letE_lean); (mdata_out, mdata_lean); (natVal_5_out, natVal_5_lean);
   (natVal_int_7_out, natVal_int_7_lean); (no_recs_nonrec_out, no_recs_nonrec_lean); (opaque_out, opaque_lean);
   (sort_imax_max_poly_out, sort_imax_max_poly_lean); (weird_name_out, weird_name_lean);
   (imax_mask_out, imax_mask_lean)].

Example fixtures_roundtrip : forallb (fun '(o, l) => roundtrip_ok o l) fixtures = true.
Proof. vm_compute. reflexivity. Qed.

(** The numbers of declarations compared. *)
Example fixtures_sizes :
  map (fun '(_, l) => option_map (@List.length _) (canon_x (lean_decls l))) fixtures =
  map Some [1; 2; 2; 2; 2; 2; 2; 1; 2; 2; 2; 2].
Proof. vm_compute. reflexivity. Qed.

(** The normal form is a fixpoint, and [lfile_of] prints it as a file
    that [resolve] reads back to it. *)
Definition print_x (xs : list xdecl) : string := print_lean (lfile_of xs).

Definition fixpoint_ok (lean : list string) : bool :=
  match canon_x (lean_decls lean) with
  | Some xs =>
    match canon_x xs, resolve (lfile_of xs) with
    | Some ys, IOk zs => String.eqb (print_x ys) (print_x xs) && String.eqb (print_x zs) (print_x xs)
    | _, _ => false
    end
  | None => false
  end.

Example fixtures_fixpoint : forallb (fun '(_, l) => fixpoint_ok l) fixtures = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Every declaration reads back *)

(** The number of declarations read back at mask 0 (inductive blocks
    with their recursors, constants, quotient primitives), or why one
    does not read back.  These two have no declaration at a nonzero mask,
    so no input is needed. *)
Definition reads (Σ : option global_env) : option (string + nat) :=
  option_map (fun Σ => match back_x_explain [] Σ with inr xs => inr (List.length xs) | inl m => inl m end) Σ.

Example recursors_reads : reads (fixture_env recursors_out) = Some (inr 3).
Proof. vm_compute. reflexivity. Qed.

Example quot_primitives_reads : reads (fixture_env quot_primitives_out) = Some (inr 5).
Proof. vm_compute. reflexivity. Qed.

(** ** Mutations *)

Definition update (k : kername) (g : global_decl -> global_decl) (Σ : global_env) : global_env :=
  {| universes := universes Σ;
     declarations := map (fun '(k', d) => (k', if Kername.eqb k k' then g d else d)) (declarations Σ);
     retroknowledge := retroknowledge Σ |}.

Definition without (k : kername) (Σ : global_env) : global_env :=
  {| universes := universes Σ; declarations := filter (fun '(k', _) => negb (Kername.eqb k k')) (declarations Σ);
     retroknowledge := retroknowledge Σ |}.

Definition map_const (g : constant_body -> constant_body) (d : global_decl) : global_decl :=
  match d with ConstantDecl c => ConstantDecl (g c) | d => d end.

Definition with_body (g : term -> term) (c : constant_body) : constant_body :=
  {| cst_type := cst_type c; cst_body := option_map g (cst_body c); cst_universes := cst_universes c;
     cst_relevance := cst_relevance c |}.

Definition with_type (ty : term) (c : constant_body) : constant_body :=
  {| cst_type := ty; cst_body := cst_body c; cst_universes := cst_universes c; cst_relevance := cst_relevance c |}.

Definition decl_of (G : benv) (k : kername) : option constant_body :=
  match lookup G k with Some (ConstantDecl c) => Some c | _ => None end.

(** *** The round trip *)

Definition five : kername := kn [NStr "five"] 0.

Example roundtrip_same : roundtrip_ok natVal_5_out natVal_5_lean = true.
Proof. vm_compute. reflexivity. Qed.

Example roundtrip_other_export : roundtrip_ok natVal_5_out axiom_lean = false.
Proof. vm_compute. reflexivity. Qed.

Example roundtrip_without :
  roundtrip_env (option_map (without five) (parse_env (unlines natVal_5_out))) natVal_5_lean = false.
Proof. vm_compute. reflexivity. Qed.

Example roundtrip_other_body :
  roundtrip_env (option_map (update five (map_const (with_body (fun _ => tRel 0)))) (parse_env (unlines natVal_5_out)))
    natVal_5_lean = false.
Proof. vm_compute. reflexivity. Qed.

(** *** At a mask: [c] at mask 2 with the type [Sort u] that a
    specialisation of the mask-0 normal form ([Sort (max u v)], [v :=
    0]) gives, instead of [SProp]. *)
Definition c_at_2 : kername := kn [NStr "c"] 2.

Definition imax_specialised : option global_env :=
  option_map (update c_at_2 (map_const (with_type (tSort (Sort.sType (Universe.of_level (Level.lvar 0)))))))
    (parse_env (unlines imax_mask_out)).

Example imax_mask_specialised : roundtrip_env imax_specialised imax_mask_lean = false.
Proof. vm_compute. reflexivity. Qed.

Example imax_mask_specialised_explain :
  option_map (back_x_explain (lean_decls imax_mask_lean)) (option_map norm_template imax_specialised) =
  Some (inl (string_of_kername c_at_2 ^ ": not the input's declaration at its mask")).
Proof. vm_compute. reflexivity. Qed.

(** *** Recursors *)

(** [g] at the first subterm under the fixpoint and the abstractions. *)
Fixpoint under_lambdas (g : term -> term) (t : term) : term :=
  match t with
  | tLambda na a b => tLambda na a (under_lambdas g b)
  | t => g t
  end.

Definition inside (g : term -> term) (t : term) : term :=
  match t with
  | tFix [d] i =>
    tFix [{| dname := dname d; dtype := dtype d; dbody := under_lambdas g (dbody d); rarg := rarg d |}] i
  | t => under_lambdas g t
  end.

(** The reading of the recursor [n] at mask 0 of [recursors] after [g]. *)
Definition rec_after (n : lean_name) (g : term -> term) : option xrec :=
  Σ <- fixture_env recursors_out ;;
  let k := kn_rec n 0 in
  let G := benv_of (update k (map_const (with_body g)) Σ) in
  c <- decl_of G k ;;
  ns <- names_at G k false ;;
  option_map snd (back_rec G {| be_names := ns; be_mask := 0 |} k c).

Definition last_two_swapped (t : term) : term :=
  match t with
  | tApp h args =>
    match List.rev args with
    | a :: b :: rest => tApp h (List.rev (b :: a :: rest))
    | _ => t
    end
  | t => t
  end.

Definition last_replaced (x : term) (t : term) : term :=
  match t with
  | tApp h args =>
    match List.rev args with
    | _ :: rest => tApp h (List.rev (x :: rest))
    | _ => t
    end
  | t => t
  end.

(** The second branch of an elimination with one more field. *)
Definition wider_second_branch (t : term) : term :=
  match t with
  | tCase ci p c [b0; b1] =>
    tCase ci p c [b0; {| bcontext := List.app (bcontext b1) [{| binder_name := nAnon; binder_relevance := Relevant |}];
                        bbody := bbody b1 |}]
  | t => t
  end.

Definition Nat_rec : lean_name := [NStr "Nat"; NStr "rec"].

Example nat_rec_reads : is_some (rec_after Nat_rec (fun t => t)) = true.
Proof. vm_compute. reflexivity. Qed.

(** [Nat] is recursive: its recursor without the fixpoint. *)
Example nat_rec_no_fix : rec_after Nat_rec (fun t => match t with tFix [d] _ => dbody d | t => t end) = None.
Proof. vm_compute. reflexivity. Qed.

(** A branch whose context has one more field than its constructor. *)
Example nat_rec_arity : rec_after Nat_rec (inside wider_second_branch) = None.
Proof. vm_compute. reflexivity. Qed.

(** [PairBox.rec] (an eta record) with its last two projections
    swapped, or with the major premise in place of a projection. *)
Definition PairBox_rec : lean_name := [NStr "PairBox"; NStr "rec"].

Example pairbox_rec_reads : is_some (rec_after PairBox_rec (fun t => t)) = true.
Proof. vm_compute. reflexivity. Qed.

Example pairbox_rec_swapped : rec_after PairBox_rec (inside last_two_swapped) = None.
Proof. vm_compute. reflexivity. Qed.

Example pairbox_rec_other_field : rec_after PairBox_rec (inside (last_replaced (tRel 0))) = None.
Proof. vm_compute. reflexivity. Qed.

(** [IndexProof.rec] (an indexed proposition whose fields are its
    indices) with another variable as its last field. *)
Definition IndexProof_rec : lean_name := [NStr "IndexProof"; NStr "rec"].

Example indexproof_rec_reads : is_some (rec_after IndexProof_rec (fun t => t)) = true.
Proof. vm_compute. reflexivity. Qed.

Example indexproof_rec_other_field : rec_after IndexProof_rec (inside (last_replaced (tRel 0))) = None.
Proof. vm_compute. reflexivity. Qed.

(** *** Quotients *)

(** [Quot.lift] with its own body, and with the body of [Quot.ind]. *)
Definition quot_lift_with (body_from : kername) : option bool :=
  Σ <- fixture_env quot_primitives_out ;;
  let G := benv_of Σ in
  let k := kn quot_lift_name 0 in
  c <- decl_of G k ;;
  c' <- decl_of G body_from ;;
  Some (quot_const_ok k (with_body (fun _ => match cst_body c' with Some b => b | None => tRel 0 end) c)).

Example quot_lift_own : quot_lift_with (kn quot_lift_name 0) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example quot_lift_other : quot_lift_with (kn quot_ind_name 0) = Some false.
Proof. vm_compute. reflexivity. Qed.

(** The certificate of [Quot.lift] naming [Quot.ind]. *)
Example quot_cert_other :
  (Σ <- fixture_env quot_primitives_out ;;
   let G := benv_of Σ in
   let k := quot_cert_of (kn quot_lift_name 0) in
   c <- decl_of G k ;;
   ns <- names_at G k false ;;
   let be := {| be_names := ns; be_mask := 0 |} in
   Some (is_some (back_quot_cert G be k c),
         is_some (back_quot_cert G be k (with_body (fun _ => tConst (kn quot_ind_name 0) (own_instance be)) c)))) =
  Some (true, false).
Proof. vm_compute. reflexivity. Qed.

(** A [Quot] block without its certificate, a certificate of [Quot.lift]
    without the constant. *)
Example quot_without_cert :
  reads (option_map (without (quot_cert_of (kn quot_name 0))) (fixture_env quot_primitives_out)) =
  Some (inl (string_of_kername (kn quot_name 0) ^ ": a quotient primitive without its certificate")).
Proof. vm_compute. reflexivity. Qed.

Example quot_without_lift :
  reads (option_map (without (kn quot_lift_name 0)) (fixture_env quot_primitives_out)) =
  Some (inl (string_of_kername (quot_cert_of (kn quot_lift_name 0)) ^ ": certifies a missing primitive")).
Proof. vm_compute. reflexivity. Qed.

(** *** Constructor-parameter certificates *)

Definition Box : lean_name := [NStr "Box"].
Definition Box_rec : lean_name := [NStr "Box"; NStr "rec"].
Definition box_cert : kername := ctor_params_name [NStr "Box"; NStr "mk"] 0.

(** The binder names of the first [n] products are not compared. *)
Fixpoint anon_params (n : nat) (x : xexpr) : xexpr :=
  match n, x with
  | S n, XPi _ a b => XPi [] a (anon_params n b)
  | _, x => x
  end.

Definition strip_ind (i : xind) : xind :=
  {| xi_name := xi_name i; xi_univs := xi_univs i; xi_type := xi_type i; xi_nparams := xi_nparams i;
     xi_nindices := xi_nindices i; xi_recursive := xi_recursive i;
     xi_ctors := map (fun c => {| xk_name := xk_name c; xk_type := anon_params (xi_nparams i) (xk_type c);
                                  xk_nfields := xk_nfields c |}) (xi_ctors i);
     xi_recs := [] |}.

Definition box_readings : option (xind * xrec) :=
  Σ <- fixture_env ctor_param_conv_out ;;
  let G := benv_of Σ in
  m <- (match lookup G (kn Box 0) with Some (InductiveDecl m) => Some m | _ => None end) ;;
  i <- back_ind G {| be_names := []; be_mask := 0 |} (kn Box 0) m ;;
  c <- decl_of G (kn_rec Box_rec 0) ;;
  ns <- names_at G (kn_rec Box_rec 0) false ;;
  r <- back_rec G {| be_names := ns; be_mask := 0 |} (kn_rec Box_rec 0) c ;;
  Some (strip_ind i, snd r).

Definition box_export : option (xind * xrec) :=
  match lean_decls ctor_param_conv_lean with
  | [XDInd i] => match xi_recs i with [r] => Some (strip_ind i, r) | _ => None end
  | _ => None
  end.

(** [Box]'s constructor has the parameter type [(fun α : Type 1 => α)
    Type], restored from its certificate: the readings are the export. *)
Example ctor_param_conv_exact : is_some box_export = true /\ box_readings = box_export.
Proof. split; vm_compute; reflexivity. Qed.

(** [Box.mk] with its certificate, and without: then it comes back with
    the arity's parameter type [Type], not the export's. *)
Definition box_ctor_type (Σ : global_env) : option xexpr :=
  let G := benv_of Σ in
  match lookup G (kn Box 0) with
  | Some (InductiveDecl m) =>
    match back_ind G {| be_names := []; be_mask := 0 |} (kn Box 0) m with
    | Some {| xi_ctors := [c] |} => Some (anon_params 1 (xk_type c))
    | _ => None
    end
  | _ => None
  end.

Example box_with_cert :
  option_map box_ctor_type (fixture_env ctor_param_conv_out) =
  Some (Some (XPi [] (XApp (XLam [NStr "α"] (XSort (LvSucc (LvSucc LvZero))) (XBVar 0)) (XSort (LvSucc LvZero)))
    (XPi [NStr "a"] (XBVar 0) (XApp (XConst Box []) (XBVar 1))))).
Proof. vm_compute. reflexivity. Qed.

Example box_without_cert :
  option_map box_ctor_type (option_map (without box_cert) (fixture_env ctor_param_conv_out)) =
  Some (Some (XPi [] (XSort (LvSucc LvZero)) (XPi [NStr "a"] (XBVar 0) (XApp (XConst Box []) (XBVar 1))))).
Proof. vm_compute. reflexivity. Qed.

(** A certificate of another type certifies nothing, and the block does
    not read back. *)
Definition box_bad_cert : option global_env :=
  option_map (update box_cert (map_const (with_type (tSort Sort.sSProp)))) (fixture_env ctor_param_conv_out).

Example box_bad_cert_ok :
  option_map (fun Σ => let G := benv_of Σ in
    match decl_of G box_cert with Some c => ctor_params_cert_ok G box_cert c | None => true end)
    box_bad_cert = Some false.
Proof. vm_compute. reflexivity. Qed.

Example box_bad_cert_ind : option_map box_ctor_type box_bad_cert = Some None.
Proof. vm_compute. reflexivity. Qed.

Example box_bad_cert_roundtrip : roundtrip_env box_bad_cert ctor_param_conv_lean = false.
Proof. vm_compute. reflexivity. Qed.

(** *** The checks that the injectivity rests on ([LeanErase]) *)

Definition Nat : kername := kn [NStr "Nat"] 0.

Definition be00 : back_env := {| be_names := []; be_mask := 0 |}.

(** A reference has the kind of its declaration: [Nat] is an inductive,
    not a constant, also for the universe parameters of a specialisation
    ([names_at]). *)
Example reference_kind :
  option_map (fun Σ => let G := benv_of Σ in
    (is_some (lean_of_term G be00 None (tInd (ind Nat) [])), is_some (lean_of_term G be00 None (tConst Nat [])),
     names_at G Nat true, names_at G Nat false)) (fixture_env natVal_5_out) =
  Some (true, false, Some [], None).
Proof. vm_compute. reflexivity. Qed.

Example reference_kind_five :
  reads (option_map (update five (map_const (with_type (tConst Nat [])))) (fixture_env natVal_5_out)) =
  Some (inl (string_of_kername five ^ ": does not read back")).
Proof. vm_compute. reflexivity. Qed.

(** A reading is in normal form: the constructor of [Box] with another
    name for the parameter than the arity's ([canon_ctor] renames it). *)
Definition rename_first (t : term) : term :=
  match t with
  | tProd na a b => tProd {| binder_name := nNamed "β"; binder_relevance := binder_relevance na |} a b
  | t => t
  end.

Definition map_ind (g : mutual_inductive_body -> mutual_inductive_body) (d : global_decl) : global_decl :=
  match d with InductiveDecl m => InductiveDecl (g m) | d => d end.

Definition map_ctor_types (g : term -> term) (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := ind_finite m; ind_npars := ind_npars m; ind_params := ind_params m;
     ind_universes := ind_universes m; ind_variance := ind_variance m;
     ind_bodies := map (fun b => {| ind_name := ind_name b; ind_indices := ind_indices b; ind_sort := ind_sort b;
        ind_type := ind_type b; ind_kelim := ind_kelim b;
        ind_ctors := map (fun c => {| cstr_name := cstr_name c; cstr_args := cstr_args c;
          cstr_indices := cstr_indices c; cstr_type := g (cstr_type c); cstr_arity := cstr_arity c |}) (ind_ctors b);
        ind_projs := ind_projs b; ind_relevance := ind_relevance b |}) (ind_bodies m) |}.

Example box_not_normal :
  reads (option_map (update (kn Box 0) (map_ind (map_ctor_types rename_first))) (fixture_env ctor_param_conv_out)) =
  Some (inl (string_of_kername (kn Box 0) ^ ": not in normal form")).
Proof. vm_compute. reflexivity. Qed.

(** A variance is not derived data. *)
Definition with_variance (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := ind_finite m; ind_npars := ind_npars m; ind_params := ind_params m;
     ind_universes := ind_universes m; ind_variance := Some []; ind_bodies := ind_bodies m |}.

Example nat_variance :
  reads (option_map (update Nat (map_ind with_variance)) (fixture_env natVal_5_out)) =
  Some (inl (string_of_kername Nat ^ ": does not read back")).
Proof. vm_compute. reflexivity. Qed.

(** Kernel names are distinct. *)
Definition twice (k : kername) (Σ : global_env) : global_env :=
  {| universes := universes Σ;
     declarations := flat_map (fun '(k', d) => if Kername.eqb k k' then [(k', d); (k', d)] else [(k', d)])
       (declarations Σ);
     retroknowledge := retroknowledge Σ |}.

Example five_twice :
  reads (option_map (twice five) (fixture_env natVal_5_out)) =
  Some (inl (string_of_kername five ^ ": duplicate kernel name")).
Proof. vm_compute. reflexivity. Qed.

(** The read-back is compared structurally with the normal form of the
    input ([back_lean]). *)
Example back_lean_structural :
  match parse_lean (unlines natVal_5_lean), parse_lean (unlines axiom_lean), fixture_env natVal_5_out with
  | Some f, Some f', Some Σ => (is_some (back_lean f Σ), is_some (back_lean f' Σ))
  | _, _, _ => (false, true)
  end = (true, false).
Proof. vm_compute. reflexivity. Qed.

(** The constructor of [Quot] reads only with the certificate of
    [Quot.mk] (so that the read-back has a declaration of its name). *)
Example quot_mk_needs_cert :
  option_map (fun Σ =>
    (is_some (ctor_name (benv_of Σ) (kn quot_name 0) 0),
     is_some (ctor_name (benv_of (without (quot_mk_cert (kn quot_name 0)) Σ)) (kn quot_name 0) 0)))
    (fixture_env quot_primitives_out) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.

(** *** The other checks of [back_x] *)

Definition with_decl (k : kername) (d : global_decl) (Σ : global_env) : global_env :=
  {| universes := universes Σ; declarations := (k, d) :: declarations Σ; retroknowledge := retroknowledge Σ |}.

(** [Σ] with a copy of the declaration [k] under the kernel name [k']
    (newest, so read last). *)
Definition copied (k k' : kername) (Σ : option global_env) : option global_env :=
  Σ <- Σ ;; d <- lookup (benv_of Σ) k ;; Some (with_decl k' d Σ).

Definition with_type_of (g : term -> term) (c : constant_body) : constant_body :=
  {| cst_type := g (cst_type c); cst_body := cst_body c; cst_universes := cst_universes c;
     cst_relevance := cst_relevance c |}.

(** Every applied constructor [c a ..] as [(fun a => c a) a ..], in
    products and applications. *)
Fixpoint eta_ctors (t : term) : term :=
  match t with
  | tProd na a b => tProd na (eta_ctors a) (eta_ctors b)
  | tApp (tConstruct i j u) args =>
    tApp (tLambda {| binder_name := nNamed "a"; binder_relevance := Relevant |}
            (tSort (sType (Universe.of_level (Level.lvar 0)))) (tApp (tConstruct i j u) [tRel 0]))
      (map eta_ctors args)
  | tApp f args => tApp (eta_ctors f) (map eta_ctors args)
  | t => t
  end.

(** A recursor at mask 0 whose reading is not in normal form ([Box.mk]
    eta-expanded in its type): found when it is attached to its
    inductive ([attach_all]). *)
Example box_rec_not_normal :
  option_map (back_x_explain (lean_decls ctor_param_conv_lean))
    (option_map (update (kn_rec Box_rec 0) (map_const (with_type_of eta_ctors))) (fixture_env ctor_param_conv_out)) =
  Some (inl "the recursor Box.rec is not in normal form").
Proof. vm_compute. reflexivity. Qed.

(** A [Quot] block at mask 2, beyond its one universe parameter. *)
Example quot_at_2 :
  reads (copied (kn quot_name 0) (kn quot_name 2) (fixture_env quot_primitives_out)) =
  Some (inl (string_of_kername (kn quot_name 2) ^ ": not the Quot block")).
Proof. vm_compute. reflexivity. Qed.

(** A kernel label that renders as [Quot.lift] is taken for the
    primitive ([is_quot_primitive_name]), and compared with it. *)
Definition quot_lift_label : kername := kn [NStr "Quot.lift"] 0.

Example quot_lift_label_primitive : is_quot_primitive_name [NStr "Quot.lift"] = true.
Proof. vm_compute. reflexivity. Qed.

Example quot_lift_label_reads :
  reads (copied (kn quot_lift_name 0) quot_lift_label (fixture_env quot_primitives_out)) =
  Some (inl (string_of_kername quot_lift_label ^ ": not the quotient primitive")).
Proof. vm_compute. reflexivity. Qed.

(** A specialisation needs a declaration of its kind at mask 0 ([names_at]):
    an inductive [five] at mask 1, where [five] at mask 0 is a constant. *)
Example five_ind_at_1 :
  reads (copied Nat (kn [NStr "five"] 1) (fixture_env natVal_5_out)) =
  Some (inl (string_of_kername (kn [NStr "five"] 1) ^ ": no declaration of its kind at mask 0")).
Proof. vm_compute. reflexivity. Qed.
