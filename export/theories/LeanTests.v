(* Distributed under the terms of the MIT license. *)
(** * Lean exports: tests

    Small examples of [parse_lean] and [print_lean], and the fixtures of
    [pipeline/fixtures/lean]: the two files written by lean4export 3.1
    ([DirectImport.ndjson], [QuotImport.ndjson], from
    [tools/lean-template-import/tests]) are printed back byte for byte,
    and the hand-written [Features.ndjson] (every record and variant,
    sparse ids, keys in any order, unknown inner keys, whitespace,
    [\u00e9] escapes, an integer [natVal], an [opaque] without
    [isUnsafe]) is printed to a fixpoint after one round.

    The fixtures are copied below, one string literal per line (a single
    literal of that size overflows the stack of the parser), with double
    quotes doubled; [unlines] puts the newlines back. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec LeanAst LeanFormat.
Import ListNotations.
Local Open Scope bs_scope.

(** The lines, each followed by a newline. *)
Definition unlines (ls : list string) : string :=
  fold_right (fun l acc => String.append l (String.String Byte.x0a acc)) String.EmptyString ls.

Definition reprint (s : string) : option string := option_map print_lean (parse_lean s).

(** Printed back byte for byte. *)
Definition reprint_identical (s : string) : bool :=
  match reprint s with
  | Some s' => String.eqb s' s
  | None => false
  end.

(** Printed back to a different string, which is printed back byte for
    byte. *)
Definition reprint_fixpoint (s : string) : bool :=
  match reprint s with
  | Some s' => negb (String.eqb s' s) && reprint_identical s'
  | None => false
  end.

(** ** Small examples *)

Definition meta_line : string := "{""meta"":{""format"":{""version"":""3.1.0""}}}".

Definition lines_of (ls : list string) : option (list lline) :=
  option_map lf_lines (parse_lean (unlines (meta_line :: ls))).

Example empty_file : lines_of [] = Some [].
Proof. vm_compute. reflexivity. Qed.

Example no_meta : parse_lean "" = None.
Proof. vm_compute. reflexivity. Qed.

(** Keys in either order, unknown inner keys, whitespace, escapes. *)
Example records_ok :
  lines_of ["{ ""str"" : {""x"": 1, ""str"": ""\u00e9"", ""pre"": 0}, ""in"": 3 }";
            "{""il"":1,""imax"":[0,0]}";
            "{""ie"":0,""sort"":1}";
            "{""ie"":1,""letE"":{""body"":0,""name"":3,""nondep"":true,""type"":0,""value"":0}}"] =
  Some [LName 3 (LNStr 0 (String.parse [Byte.xc3; Byte.xa9])); LLevel 1 (LLIMax 0 0);
        LExpr 0 (LESort 1); LExpr 1 (LELet 3 0 0 0 true)].
Proof. vm_compute. reflexivity. Qed.

(** An integer [natVal] is read as its digits and printed as a string. *)
Example natval_integer :
  option_map print_lean (parse_lean (unlines [meta_line; "{""ie"":0,""natVal"":0042}"])) =
  Some (unlines [meta_line; "{""ie"":0,""natVal"":""42""}"]).
Proof. vm_compute. reflexivity. Qed.

Example natval_not_decimal : lines_of ["{""ie"":0,""natVal"":""4_2""}"] = None.
Proof. vm_compute. reflexivity. Qed.

(** [mdata] keeps its data as they are. *)
Example mdata :
  reprint_identical (unlines [meta_line; "{""ie"":0,""sort"":0}";
    "{""ie"":1,""mdata"":{""data"":{""z"":""1"",""a"":[null,{}]},""expr"":0}}"]) = true.
Proof. vm_compute. reflexivity. Qed.

Example mdata_not_object : lines_of ["{""ie"":0,""sort"":0}"; "{""ie"":1,""mdata"":{""data"":[],""expr"":0}}"] = None.
Proof. vm_compute. reflexivity. Qed.

(** An [opaque] without [isUnsafe] is not unsafe; the key is printed. *)
Example opaque_default :
  lines_of ["{""ie"":0,""sort"":0}"; "{""opaque"":{""all"":[],""levelParams"":[],""name"":0,""type"":0,""value"":0}}"] =
  Some [LExpr 0 (LESort 0); LDecl (LOpaque {| op_name := 0; op_levelParams := []; op_type := 0; op_value := 0;
                                              op_isUnsafe := false; op_all := [] |})].
Proof. vm_compute. reflexivity. Qed.

(** Missing keys that lean4export's reader requires. *)
Example lam_without_binder_info :
  lines_of ["{""ie"":0,""sort"":0}"; "{""ie"":1,""lam"":{""body"":0,""name"":0,""type"":0}}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example let_without_nondep :
  lines_of ["{""ie"":0,""sort"":0}"; "{""ie"":1,""letE"":{""body"":0,""name"":0,""type"":0,""value"":0}}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example unknown_binder_info :
  lines_of ["{""ie"":0,""sort"":0}"; "{""ie"":1,""lam"":{""binderInfo"":""other"",""body"":0,""name"":0,""type"":0}}"] = None.
Proof. vm_compute. reflexivity. Qed.

(** Top-level key sets: exactly the id key and a tag, or one declaration. *)
Example extra_top_level_key : lines_of ["{""ie"":0,""sort"":0,""x"":1}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_id_key : lines_of ["{""in"":1,""in"":2}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example second_meta : lines_of [meta_line] = None.
Proof. vm_compute. reflexivity. Qed.

Example unknown_declaration : lines_of ["{""axiom"":{""isUnsafe"":false,""levelParams"":[],""name"":0,""type"":0},""def"":{}}"] = None.
Proof. vm_compute. reflexivity. Qed.

(** Ids. *)
Example sparse_ids :
  lines_of ["{""in"":7,""str"":{""pre"":0,""str"":""a""}}"; "{""in"":3,""num"":{""i"":1,""pre"":7}}";
            "{""ie"":9,""sort"":0}"; "{""bvar"":0,""ie"":2}"] =
  Some [LName 7 (LNStr 0 "a"); LName 3 (LNNum 7 1); LExpr 9 (LESort 0); LExpr 2 (LEBVar 0)].
Proof. vm_compute. reflexivity. Qed.

Example forward_name : lines_of ["{""in"":1,""str"":{""pre"":2,""str"":""a""}}"; "{""in"":2,""str"":{""pre"":0,""str"":""b""}}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example forward_expr : lines_of ["{""app"":{""arg"":0,""fn"":0},""ie"":1}"; "{""ie"":0,""sort"":0}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example self_reference : lines_of ["{""app"":{""arg"":0,""fn"":0},""ie"":0}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_expr_id : lines_of ["{""ie"":0,""sort"":0}"; "{""bvar"":0,""ie"":0}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example name_id_zero : lines_of ["{""in"":0,""str"":{""pre"":0,""str"":""a""}}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example level_id_zero : lines_of ["{""il"":0,""succ"":0}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example level_wrong_table : lines_of ["{""in"":1,""str"":{""pre"":0,""str"":""a""}}"; "{""ie"":0,""sort"":1}"] = None.
Proof. vm_compute. reflexivity. Qed.

Example unknown_name_in_declaration :
  lines_of ["{""ie"":0,""sort"":0}"; "{""axiom"":{""isUnsafe"":false,""levelParams"":[4],""name"":0,""type"":0}}"] = None.
Proof. vm_compute. reflexivity. Qed.

(** Duplicate declarations are the translator's business. *)
Example duplicate_declarations :
  option_map (@List.length _) (lines_of ["{""ie"":0,""sort"":0}";
    "{""axiom"":{""isUnsafe"":false,""levelParams"":[],""name"":0,""type"":0}}";
    "{""axiom"":{""isUnsafe"":false,""levelParams"":[],""name"":0,""type"":0}}"]) = Some 3.
Proof. vm_compute. reflexivity. Qed.

(** The meta object. *)
Example rocq_dialect :
  parse_lean (unlines ["{""meta"":{""format"":{""dialect"":{""name"":""rocq4all"",""version"":""2""},""version"":""3.1.0""}}}"]) = None.
Proof. vm_compute. reflexivity. Qed.

Example other_version : parse_lean (unlines ["{""meta"":{""format"":{""version"":""3.0.0""}}}"]) = None.
Proof. vm_compute. reflexivity. Qed.

Example meta_extra_key : parse_lean (unlines ["{""meta"":{""format"":{""version"":""3.1.0""}},""x"":0}"]) = None.
Proof. vm_compute. reflexivity. Qed.

Definition meta32 := "{""meta"":{""format"":{""version"":""3.2.0""}}}".

Example version32_roundtrip :
  reprint_identical (unlines [meta32;
    "{""ie"":0,""sort"":0}";
    "{""inductive"":{""ctors"":[],""recs"":[],""types"":[{""all"":[0],""ctors"":[],""hasEta"":false,""hasLargeElim"":true,""hasProjections"":false,""isImpredicative"":true,""isK"":false,""isRec"":false,""isUnsafe"":false,""levelParams"":[],""name"":0,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":0}]}}"]) = true.
Proof. vm_compute. reflexivity. Qed.

Example version32_missing_flag :
  parse_lean (unlines [meta32;
    "{""ie"":0,""sort"":0}";
    "{""inductive"":{""ctors"":[],""recs"":[],""types"":[{""all"":[0],""ctors"":[],""hasEta"":false,""hasLargeElim"":true,""hasProjections"":false,""isImpredicative"":true,""isRec"":false,""isUnsafe"":false,""levelParams"":[],""name"":0,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":0}]}}"]) = None.
Proof. vm_compute. reflexivity. Qed.

Example unsupported_version :
  parse_lean (unlines ["{""meta"":{""format"":{""version"":""3.3.0""}}}"]) = None.
Proof. vm_compute. reflexivity. Qed.

(** ** Fixtures *)

Definition direct_import : list string := [
  "{""meta"":{""exporter"":{""name"":""lean4export"",""version"":""3.1.0""},""format"":{""version"":""3.1.0""},""lean"":{""githash"":""5045d0056413266e57c625dcd7c365b10e377c52"",""version"":""4.34.1""}}}";
  "{""in"":1,""str"":{""pre"":0,""str"":""EmptyBox""}}";
  "{""in"":2,""str"":{""pre"":0,""str"":""u""}}";
  "{""il"":1,""param"":2}";
  "{""in"":3,""str"":{""pre"":0,""str"":""A""}}";
  "{""ie"":0,""sort"":1}";
  "{""il"":2,""succ"":0}";
  "{""ie"":1,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":1,""name"":3,""type"":0},""ie"":2}";
  "{""in"":4,""str"":{""pre"":1,""str"":""mk""}}";
  "{""const"":{""name"":1,""us"":[1]},""ie"":3}";
  "{""bvar"":0,""ie"":4}";
  "{""app"":{""arg"":4,""fn"":3},""ie"":5}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":5,""name"":3,""type"":0},""ie"":6}";
  "{""in"":5,""str"":{""pre"":1,""str"":""rec""}}";
  "{""in"":6,""str"":{""pre"":0,""str"":""u_1""}}";
  "{""il"":3,""param"":6}";
  "{""in"":7,""str"":{""pre"":0,""str"":""motive""}}";
  "{""in"":8,""str"":{""pre"":0,""str"":""t""}}";
  "{""ie"":7,""sort"":3}";
  "{""forallE"":{""binderInfo"":""default"",""body"":7,""name"":8,""type"":5},""ie"":8}";
  "{""in"":9,""str"":{""pre"":0,""str"":""mk""}}";
  "{""const"":{""name"":4,""us"":[1]},""ie"":9}";
  "{""bvar"":1,""ie"":10}";
  "{""app"":{""arg"":10,""fn"":9},""ie"":11}";
  "{""app"":{""arg"":11,""fn"":4},""ie"":12}";
  "{""bvar"":2,""ie"":13}";
  "{""app"":{""arg"":13,""fn"":3},""ie"":14}";
  "{""app"":{""arg"":4,""fn"":13},""ie"":15}";
  "{""forallE"":{""binderInfo"":""default"",""body"":15,""name"":8,""type"":14},""ie"":16}";
  "{""forallE"":{""binderInfo"":""default"",""body"":16,""name"":9,""type"":12},""ie"":17}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":17,""name"":7,""type"":8},""ie"":18}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":18,""name"":3,""type"":0},""ie"":19}";
  "{""ie"":20,""lam"":{""binderInfo"":""default"",""body"":4,""name"":9,""type"":12}}";
  "{""ie"":21,""lam"":{""binderInfo"":""default"",""body"":20,""name"":7,""type"":8}}";
  "{""ie"":22,""lam"":{""binderInfo"":""default"",""body"":21,""name"":3,""type"":0}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":1,""isUnsafe"":false,""levelParams"":[2],""name"":4,""numFields"":0,""numParams"":1,""type"":6}],""recs"":[{""all"":[1],""isUnsafe"":false,""k"":false,""levelParams"":[6,2],""name"":5,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":1,""rules"":[{""ctor"":4,""nfields"":0,""rhs"":22}],""type"":19}],""types"":[{""all"":[1],""ctors"":[4],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[2],""name"":1,""numIndices"":0,""numNested"":0,""numParams"":1,""type"":2}]}}";
  "{""in"":10,""str"":{""pre"":0,""str"":""Nat""}}";
  "{""in"":11,""str"":{""pre"":10,""str"":""zero""}}";
  "{""in"":12,""str"":{""pre"":10,""str"":""succ""}}";
  "{""const"":{""name"":10,""us"":[]},""ie"":23}";
  "{""in"":13,""str"":{""pre"":0,""str"":""n""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":23,""name"":13,""type"":23},""ie"":24}";
  "{""in"":14,""str"":{""pre"":10,""str"":""rec""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":8,""type"":23},""ie"":25}";
  "{""in"":15,""str"":{""pre"":0,""str"":""zero""}}";
  "{""const"":{""name"":11,""us"":[]},""ie"":26}";
  "{""app"":{""arg"":26,""fn"":4},""ie"":27}";
  "{""in"":16,""str"":{""pre"":0,""str"":""succ""}}";
  "{""in"":17,""str"":{""pre"":0,""str"":""n_ih""}}";
  "{""bvar"":3,""ie"":28}";
  "{""const"":{""name"":12,""us"":[]},""ie"":29}";
  "{""app"":{""arg"":10,""fn"":29},""ie"":30}";
  "{""app"":{""arg"":30,""fn"":28},""ie"":31}";
  "{""forallE"":{""binderInfo"":""default"",""body"":31,""name"":17,""type"":15},""ie"":32}";
  "{""forallE"":{""binderInfo"":""default"",""body"":32,""name"":13,""type"":23},""ie"":33}";
  "{""app"":{""arg"":4,""fn"":28},""ie"":34}";
  "{""forallE"":{""binderInfo"":""default"",""body"":34,""name"":8,""type"":23},""ie"":35}";
  "{""forallE"":{""binderInfo"":""default"",""body"":35,""name"":16,""type"":33},""ie"":36}";
  "{""forallE"":{""binderInfo"":""default"",""body"":36,""name"":15,""type"":27},""ie"":37}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":37,""name"":7,""type"":25},""ie"":38}";
  "{""ie"":39,""lam"":{""binderInfo"":""default"",""body"":10,""name"":16,""type"":33}}";
  "{""ie"":40,""lam"":{""binderInfo"":""default"",""body"":39,""name"":15,""type"":27}}";
  "{""ie"":41,""lam"":{""binderInfo"":""default"",""body"":40,""name"":7,""type"":25}}";
  "{""app"":{""arg"":4,""fn"":10},""ie"":42}";
  "{""const"":{""name"":14,""us"":[1]},""ie"":43}";
  "{""app"":{""arg"":28,""fn"":43},""ie"":44}";
  "{""app"":{""arg"":13,""fn"":44},""ie"":45}";
  "{""app"":{""arg"":10,""fn"":45},""ie"":46}";
  "{""app"":{""arg"":4,""fn"":46},""ie"":47}";
  "{""app"":{""arg"":47,""fn"":42},""ie"":48}";
  "{""ie"":49,""lam"":{""binderInfo"":""default"",""body"":48,""name"":13,""type"":23}}";
  "{""ie"":50,""lam"":{""binderInfo"":""default"",""body"":49,""name"":16,""type"":33}}";
  "{""ie"":51,""lam"":{""binderInfo"":""default"",""body"":50,""name"":15,""type"":27}}";
  "{""ie"":52,""lam"":{""binderInfo"":""default"",""body"":51,""name"":7,""type"":25}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":10,""isUnsafe"":false,""levelParams"":[],""name"":11,""numFields"":0,""numParams"":0,""type"":23},{""cidx"":1,""induct"":10,""isUnsafe"":false,""levelParams"":[],""name"":12,""numFields"":1,""numParams"":0,""type"":24}],""recs"":[{""all"":[10],""isUnsafe"":false,""k"":false,""levelParams"":[2],""name"":14,""numIndices"":0,""numMinors"":2,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":11,""nfields"":0,""rhs"":41},{""ctor"":12,""nfields"":1,""rhs"":52}],""type"":38}],""types"":[{""all"":[10],""ctors"":[11,12],""isRec"":true,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":10,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":1}]}}";
  "{""in"":18,""str"":{""pre"":0,""str"":""Eq""}}";
  "{""in"":19,""str"":{""pre"":0,""str"":""α""}}";
  "{""in"":20,""str"":{""pre"":0,""str"":""a""}}";
  "{""in"":21,""str"":{""pre"":20,""str"":""_@""}}";
  "{""in"":22,""str"":{""pre"":21,""str"":""_internal""}}";
  "{""in"":23,""str"":{""pre"":22,""str"":""_hyg""}}";
  "{""in"":24,""num"":{""i"":0,""pre"":23}}";
  "{""ie"":53,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":53,""name"":24,""type"":10},""ie"":54}";
  "{""forallE"":{""binderInfo"":""default"",""body"":54,""name"":24,""type"":4},""ie"":55}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":55,""name"":19,""type"":7},""ie"":56}";
  "{""in"":25,""str"":{""pre"":18,""str"":""refl""}}";
  "{""const"":{""name"":18,""us"":[3]},""ie"":57}";
  "{""app"":{""arg"":10,""fn"":57},""ie"":58}";
  "{""app"":{""arg"":4,""fn"":58},""ie"":59}";
  "{""app"":{""arg"":4,""fn"":59},""ie"":60}";
  "{""forallE"":{""binderInfo"":""default"",""body"":60,""name"":20,""type"":4},""ie"":61}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":61,""name"":19,""type"":7},""ie"":62}";
  "{""in"":26,""str"":{""pre"":18,""str"":""rec""}}";
  "{""app"":{""arg"":13,""fn"":57},""ie"":63}";
  "{""app"":{""arg"":10,""fn"":63},""ie"":64}";
  "{""app"":{""arg"":4,""fn"":64},""ie"":65}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":8,""type"":65},""ie"":66}";
  "{""forallE"":{""binderInfo"":""default"",""body"":66,""name"":24,""type"":10},""ie"":67}";
  "{""in"":27,""str"":{""pre"":0,""str"":""refl""}}";
  "{""app"":{""arg"":10,""fn"":4},""ie"":68}";
  "{""const"":{""name"":25,""us"":[3]},""ie"":69}";
  "{""app"":{""arg"":13,""fn"":69},""ie"":70}";
  "{""app"":{""arg"":10,""fn"":70},""ie"":71}";
  "{""app"":{""arg"":71,""fn"":68},""ie"":72}";
  "{""bvar"":4,""ie"":73}";
  "{""app"":{""arg"":73,""fn"":57},""ie"":74}";
  "{""app"":{""arg"":28,""fn"":74},""ie"":75}";
  "{""app"":{""arg"":4,""fn"":75},""ie"":76}";
  "{""app"":{""arg"":10,""fn"":28},""ie"":77}";
  "{""app"":{""arg"":4,""fn"":77},""ie"":78}";
  "{""forallE"":{""binderInfo"":""default"",""body"":78,""name"":8,""type"":76},""ie"":79}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":79,""name"":24,""type"":28},""ie"":80}";
  "{""forallE"":{""binderInfo"":""default"",""body"":80,""name"":27,""type"":72},""ie"":81}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":81,""name"":7,""type"":67},""ie"":82}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":82,""name"":24,""type"":4},""ie"":83}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":83,""name"":19,""type"":7},""ie"":84}";
  "{""ie"":85,""lam"":{""binderInfo"":""default"",""body"":4,""name"":27,""type"":72}}";
  "{""ie"":86,""lam"":{""binderInfo"":""default"",""body"":85,""name"":7,""type"":67}}";
  "{""ie"":87,""lam"":{""binderInfo"":""default"",""body"":86,""name"":24,""type"":4}}";
  "{""ie"":88,""lam"":{""binderInfo"":""implicit"",""body"":87,""name"":19,""type"":7}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":18,""isUnsafe"":false,""levelParams"":[6],""name"":25,""numFields"":0,""numParams"":2,""type"":62}],""recs"":[{""all"":[18],""isUnsafe"":false,""k"":true,""levelParams"":[2,6],""name"":26,""numIndices"":1,""numMinors"":1,""numMotives"":1,""numParams"":2,""rules"":[{""ctor"":25,""nfields"":0,""rhs"":88}],""type"":84}],""types"":[{""all"":[18],""ctors"":[25],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[6],""name"":18,""numIndices"":1,""numNested"":0,""numParams"":2,""type"":56}]}}";
  "{""in"":28,""str"":{""pre"":0,""str"":""rfl""}}";
  "{""const"":{""name"":18,""us"":[1]},""ie"":89}";
  "{""app"":{""arg"":10,""fn"":89},""ie"":90}";
  "{""app"":{""arg"":4,""fn"":90},""ie"":91}";
  "{""app"":{""arg"":4,""fn"":91},""ie"":92}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":92,""name"":20,""type"":4},""ie"":93}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":93,""name"":19,""type"":0},""ie"":94}";
  "{""const"":{""name"":25,""us"":[1]},""ie"":95}";
  "{""app"":{""arg"":10,""fn"":95},""ie"":96}";
  "{""app"":{""arg"":4,""fn"":96},""ie"":97}";
  "{""ie"":98,""lam"":{""binderInfo"":""implicit"",""body"":97,""name"":20,""type"":4}}";
  "{""ie"":99,""lam"":{""binderInfo"":""implicit"",""body"":98,""name"":19,""type"":0}}";
  "{""def"":{""all"":[28],""hints"":{""regular"":1},""levelParams"":[2],""name"":28,""safety"":""safe"",""type"":94,""value"":99}}";
  "{""in"":29,""str"":{""pre"":0,""str"":""emptyEta""}}";
  "{""in"":30,""str"":{""pre"":0,""str"":""x""}}";
  "{""const"":{""name"":1,""us"":[2]},""ie"":100}";
  "{""app"":{""arg"":23,""fn"":100},""ie"":101}";
  "{""const"":{""name"":18,""us"":[2]},""ie"":102}";
  "{""app"":{""arg"":101,""fn"":102},""ie"":103}";
  "{""app"":{""arg"":4,""fn"":103},""ie"":104}";
  "{""const"":{""name"":4,""us"":[2]},""ie"":105}";
  "{""app"":{""arg"":23,""fn"":105},""ie"":106}";
  "{""app"":{""arg"":106,""fn"":104},""ie"":107}";
  "{""forallE"":{""binderInfo"":""default"",""body"":107,""name"":30,""type"":101},""ie"":108}";
  "{""const"":{""name"":28,""us"":[2]},""ie"":109}";
  "{""app"":{""arg"":101,""fn"":109},""ie"":110}";
  "{""app"":{""arg"":4,""fn"":110},""ie"":111}";
  "{""ie"":112,""lam"":{""binderInfo"":""default"",""body"":111,""name"":30,""type"":101}}";
  "{""thm"":{""all"":[29],""levelParams"":[],""name"":29,""type"":108,""value"":112}}";
  "{""in"":31,""str"":{""pre"":0,""str"":""point""}}";
  "{""opaque"":{""all"":[31],""isUnsafe"":false,""levelParams"":[],""name"":31,""type"":101,""value"":106}}";
  "{""in"":32,""str"":{""pre"":0,""str"":""opaqueEta""}}";
  "{""const"":{""name"":31,""us"":[]},""ie"":113}";
  "{""app"":{""arg"":113,""fn"":103},""ie"":114}";
  "{""app"":{""arg"":106,""fn"":114},""ie"":115}";
  "{""app"":{""arg"":113,""fn"":110},""ie"":116}";
  "{""thm"":{""all"":[32],""levelParams"":[],""name"":32,""type"":115,""value"":116}}";
  "{""in"":33,""str"":{""pre"":0,""str"":""PairBox""}}";
  "{""il"":4,""succ"":1}";
  "{""ie"":117,""sort"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":117,""name"":3,""type"":117},""ie"":118}";
  "{""in"":34,""str"":{""pre"":33,""str"":""mk""}}";
  "{""in"":35,""str"":{""pre"":0,""str"":""left""}}";
  "{""in"":36,""str"":{""pre"":0,""str"":""right""}}";
  "{""const"":{""name"":33,""us"":[1]},""ie"":119}";
  "{""app"":{""arg"":13,""fn"":119},""ie"":120}";
  "{""forallE"":{""binderInfo"":""default"",""body"":120,""name"":36,""type"":10},""ie"":121}";
  "{""forallE"":{""binderInfo"":""default"",""body"":121,""name"":35,""type"":4},""ie"":122}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":122,""name"":3,""type"":117},""ie"":123}";
  "{""in"":37,""str"":{""pre"":33,""str"":""rec""}}";
  "{""app"":{""arg"":4,""fn"":119},""ie"":124}";
  "{""forallE"":{""binderInfo"":""default"",""body"":7,""name"":8,""type"":124},""ie"":125}";
  "{""const"":{""name"":34,""us"":[1]},""ie"":126}";
  "{""app"":{""arg"":28,""fn"":126},""ie"":127}";
  "{""app"":{""arg"":10,""fn"":127},""ie"":128}";
  "{""app"":{""arg"":4,""fn"":128},""ie"":129}";
  "{""app"":{""arg"":129,""fn"":13},""ie"":130}";
  "{""forallE"":{""binderInfo"":""default"",""body"":130,""name"":36,""type"":13},""ie"":131}";
  "{""forallE"":{""binderInfo"":""default"",""body"":131,""name"":35,""type"":10},""ie"":132}";
  "{""forallE"":{""binderInfo"":""default"",""body"":15,""name"":8,""type"":120},""ie"":133}";
  "{""forallE"":{""binderInfo"":""default"",""body"":133,""name"":9,""type"":132},""ie"":134}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":134,""name"":7,""type"":125},""ie"":135}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":135,""name"":3,""type"":117},""ie"":136}";
  "{""app"":{""arg"":10,""fn"":13},""ie"":137}";
  "{""app"":{""arg"":4,""fn"":137},""ie"":138}";
  "{""ie"":139,""lam"":{""binderInfo"":""default"",""body"":138,""name"":36,""type"":28}}";
  "{""ie"":140,""lam"":{""binderInfo"":""default"",""body"":139,""name"":35,""type"":13}}";
  "{""ie"":141,""lam"":{""binderInfo"":""default"",""body"":140,""name"":9,""type"":132}}";
  "{""ie"":142,""lam"":{""binderInfo"":""default"",""body"":141,""name"":7,""type"":125}}";
  "{""ie"":143,""lam"":{""binderInfo"":""default"",""body"":142,""name"":3,""type"":117}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":33,""isUnsafe"":false,""levelParams"":[2],""name"":34,""numFields"":2,""numParams"":1,""type"":123}],""recs"":[{""all"":[33],""isUnsafe"":false,""k"":false,""levelParams"":[6,2],""name"":37,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":1,""rules"":[{""ctor"":34,""nfields"":2,""rhs"":143}],""type"":136}],""types"":[{""all"":[33],""ctors"":[34],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[2],""name"":33,""numIndices"":0,""numNested"":0,""numParams"":1,""type"":118}]}}";
  "{""in"":38,""str"":{""pre"":33,""str"":""left""}}";
  "{""in"":39,""str"":{""pre"":0,""str"":""self""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":10,""name"":39,""type"":124},""ie"":144}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":144,""name"":3,""type"":117},""ie"":145}";
  "{""ie"":146,""proj"":{""idx"":0,""struct"":4,""typeName"":33}}";
  "{""ie"":147,""lam"":{""binderInfo"":""default"",""body"":146,""name"":39,""type"":124}}";
  "{""ie"":148,""lam"":{""binderInfo"":""default"",""body"":147,""name"":3,""type"":117}}";
  "{""def"":{""all"":[38],""hints"":""abbrev"",""levelParams"":[2],""name"":38,""safety"":""safe"",""type"":145,""value"":148}}";
  "{""in"":40,""str"":{""pre"":33,""str"":""right""}}";
  "{""ie"":149,""proj"":{""idx"":1,""struct"":4,""typeName"":33}}";
  "{""ie"":150,""lam"":{""binderInfo"":""default"",""body"":149,""name"":39,""type"":124}}";
  "{""ie"":151,""lam"":{""binderInfo"":""default"",""body"":150,""name"":3,""type"":117}}";
  "{""def"":{""all"":[40],""hints"":""abbrev"",""levelParams"":[2],""name"":40,""safety"":""safe"",""type"":145,""value"":151}}";
  "{""in"":41,""str"":{""pre"":0,""str"":""pairEta""}}";
  "{""in"":42,""str"":{""pre"":0,""str"":""p""}}";
  "{""const"":{""name"":33,""us"":[0]},""ie"":152}";
  "{""app"":{""arg"":23,""fn"":152},""ie"":153}";
  "{""app"":{""arg"":153,""fn"":102},""ie"":154}";
  "{""const"":{""name"":34,""us"":[0]},""ie"":155}";
  "{""app"":{""arg"":23,""fn"":155},""ie"":156}";
  "{""const"":{""name"":38,""us"":[0]},""ie"":157}";
  "{""app"":{""arg"":23,""fn"":157},""ie"":158}";
  "{""app"":{""arg"":4,""fn"":158},""ie"":159}";
  "{""app"":{""arg"":159,""fn"":156},""ie"":160}";
  "{""const"":{""name"":40,""us"":[0]},""ie"":161}";
  "{""app"":{""arg"":23,""fn"":161},""ie"":162}";
  "{""app"":{""arg"":4,""fn"":162},""ie"":163}";
  "{""app"":{""arg"":163,""fn"":160},""ie"":164}";
  "{""app"":{""arg"":164,""fn"":154},""ie"":165}";
  "{""app"":{""arg"":4,""fn"":165},""ie"":166}";
  "{""forallE"":{""binderInfo"":""default"",""body"":166,""name"":42,""type"":153},""ie"":167}";
  "{""app"":{""arg"":153,""fn"":109},""ie"":168}";
  "{""app"":{""arg"":164,""fn"":168},""ie"":169}";
  "{""ie"":170,""lam"":{""binderInfo"":""default"",""body"":169,""name"":42,""type"":153}}";
  "{""thm"":{""all"":[41],""levelParams"":[],""name"":41,""type"":167,""value"":170}}";
  "{""in"":43,""str"":{""pre"":0,""str"":""Chain""}}";
  "{""in"":44,""str"":{""pre"":43,""str"":""nil""}}";
  "{""in"":45,""str"":{""pre"":43,""str"":""next""}}";
  "{""const"":{""name"":43,""us"":[]},""ie"":171}";
  "{""in"":46,""str"":{""pre"":0,""str"":""tail""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":171,""name"":46,""type"":171},""ie"":172}";
  "{""in"":47,""str"":{""pre"":43,""str"":""rec""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":8,""type"":171},""ie"":173}";
  "{""in"":48,""str"":{""pre"":0,""str"":""nil""}}";
  "{""const"":{""name"":44,""us"":[]},""ie"":174}";
  "{""app"":{""arg"":174,""fn"":4},""ie"":175}";
  "{""in"":49,""str"":{""pre"":0,""str"":""next""}}";
  "{""in"":50,""str"":{""pre"":0,""str"":""tail_ih""}}";
  "{""const"":{""name"":45,""us"":[]},""ie"":176}";
  "{""app"":{""arg"":10,""fn"":176},""ie"":177}";
  "{""app"":{""arg"":177,""fn"":28},""ie"":178}";
  "{""forallE"":{""binderInfo"":""default"",""body"":178,""name"":50,""type"":15},""ie"":179}";
  "{""forallE"":{""binderInfo"":""default"",""body"":179,""name"":46,""type"":171},""ie"":180}";
  "{""forallE"":{""binderInfo"":""default"",""body"":34,""name"":8,""type"":171},""ie"":181}";
  "{""forallE"":{""binderInfo"":""default"",""body"":181,""name"":49,""type"":180},""ie"":182}";
  "{""forallE"":{""binderInfo"":""default"",""body"":182,""name"":48,""type"":175},""ie"":183}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":183,""name"":7,""type"":173},""ie"":184}";
  "{""ie"":185,""lam"":{""binderInfo"":""default"",""body"":10,""name"":49,""type"":180}}";
  "{""ie"":186,""lam"":{""binderInfo"":""default"",""body"":185,""name"":48,""type"":175}}";
  "{""ie"":187,""lam"":{""binderInfo"":""default"",""body"":186,""name"":7,""type"":173}}";
  "{""const"":{""name"":47,""us"":[1]},""ie"":188}";
  "{""app"":{""arg"":28,""fn"":188},""ie"":189}";
  "{""app"":{""arg"":13,""fn"":189},""ie"":190}";
  "{""app"":{""arg"":10,""fn"":190},""ie"":191}";
  "{""app"":{""arg"":4,""fn"":191},""ie"":192}";
  "{""app"":{""arg"":192,""fn"":42},""ie"":193}";
  "{""ie"":194,""lam"":{""binderInfo"":""default"",""body"":193,""name"":46,""type"":171}}";
  "{""ie"":195,""lam"":{""binderInfo"":""default"",""body"":194,""name"":49,""type"":180}}";
  "{""ie"":196,""lam"":{""binderInfo"":""default"",""body"":195,""name"":48,""type"":175}}";
  "{""ie"":197,""lam"":{""binderInfo"":""default"",""body"":196,""name"":7,""type"":173}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":43,""isUnsafe"":false,""levelParams"":[],""name"":44,""numFields"":0,""numParams"":0,""type"":171},{""cidx"":1,""induct"":43,""isUnsafe"":false,""levelParams"":[],""name"":45,""numFields"":1,""numParams"":0,""type"":172}],""recs"":[{""all"":[43],""isUnsafe"":false,""k"":false,""levelParams"":[2],""name"":47,""numIndices"":0,""numMinors"":2,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":44,""nfields"":0,""rhs"":187},{""ctor"":45,""nfields"":1,""rhs"":197}],""type"":184}],""types"":[{""all"":[43],""ctors"":[44,45],""isRec"":true,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":43,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":1}]}}";
  "{""in"":51,""str"":{""pre"":0,""str"":""copyChain""}}";
  "{""const"":{""name"":47,""us"":[2]},""ie"":198}";
  "{""in"":52,""str"":{""pre"":30,""str"":""_@""}}";
  "{""in"":53,""str"":{""pre"":52,""str"":""DirectImport""}}";
  "{""in"":54,""num"":{""i"":3479778687,""pre"":53}}";
  "{""in"":55,""str"":{""pre"":54,""str"":""_hygCtx""}}";
  "{""in"":56,""str"":{""pre"":55,""str"":""_hyg""}}";
  "{""in"":57,""num"":{""i"":6,""pre"":56}}";
  "{""ie"":199,""lam"":{""binderInfo"":""default"",""body"":171,""name"":57,""type"":171}}";
  "{""app"":{""arg"":199,""fn"":198},""ie"":200}";
  "{""app"":{""arg"":174,""fn"":200},""ie"":201}";
  "{""in"":58,""num"":{""i"":12,""pre"":56}}";
  "{""in"":59,""str"":{""pre"":0,""str"":""copied""}}";
  "{""app"":{""arg"":4,""fn"":176},""ie"":202}";
  "{""ie"":203,""lam"":{""binderInfo"":""default"",""body"":202,""name"":59,""type"":171}}";
  "{""ie"":204,""lam"":{""binderInfo"":""default"",""body"":203,""name"":58,""type"":171}}";
  "{""app"":{""arg"":204,""fn"":201},""ie"":205}";
  "{""app"":{""arg"":4,""fn"":205},""ie"":206}";
  "{""ie"":207,""lam"":{""binderInfo"":""default"",""body"":206,""name"":8,""type"":171}}";
  "{""def"":{""all"":[51],""hints"":{""regular"":1},""levelParams"":[],""name"":51,""safety"":""safe"",""type"":172,""value"":207}}";
  "{""in"":60,""str"":{""pre"":0,""str"":""copyNext""}}";
  "{""app"":{""arg"":171,""fn"":102},""ie"":208}";
  "{""const"":{""name"":51,""us"":[]},""ie"":209}";
  "{""app"":{""arg"":174,""fn"":176},""ie"":210}";
  "{""app"":{""arg"":210,""fn"":209},""ie"":211}";
  "{""app"":{""arg"":211,""fn"":208},""ie"":212}";
  "{""app"":{""arg"":210,""fn"":212},""ie"":213}";
  "{""app"":{""arg"":171,""fn"":109},""ie"":214}";
  "{""app"":{""arg"":211,""fn"":214},""ie"":215}";
  "{""thm"":{""all"":[60],""levelParams"":[],""name"":60,""type"":213,""value"":215}}";
  "{""in"":61,""str"":{""pre"":0,""str"":""True""}}";
  "{""in"":62,""str"":{""pre"":61,""str"":""intro""}}";
  "{""const"":{""name"":61,""us"":[]},""ie"":216}";
  "{""in"":63,""str"":{""pre"":61,""str"":""rec""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":8,""type"":216},""ie"":217}";
  "{""in"":64,""str"":{""pre"":0,""str"":""intro""}}";
  "{""const"":{""name"":62,""us"":[]},""ie"":218}";
  "{""app"":{""arg"":218,""fn"":4},""ie"":219}";
  "{""forallE"":{""binderInfo"":""default"",""body"":15,""name"":8,""type"":216},""ie"":220}";
  "{""forallE"":{""binderInfo"":""default"",""body"":220,""name"":64,""type"":219},""ie"":221}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":221,""name"":7,""type"":217},""ie"":222}";
  "{""ie"":223,""lam"":{""binderInfo"":""default"",""body"":4,""name"":64,""type"":219}}";
  "{""ie"":224,""lam"":{""binderInfo"":""default"",""body"":223,""name"":7,""type"":217}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":61,""isUnsafe"":false,""levelParams"":[],""name"":62,""numFields"":0,""numParams"":0,""type"":216}],""recs"":[{""all"":[61],""isUnsafe"":false,""k"":true,""levelParams"":[2],""name"":63,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":62,""nfields"":0,""rhs"":224}],""type"":222}],""types"":[{""all"":[61],""ctors"":[62],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":61,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":53}]}}";
  "{""in"":65,""str"":{""pre"":0,""str"":""ProofBeforeData""}}";
  "{""in"":66,""str"":{""pre"":65,""str"":""mk""}}";
  "{""in"":67,""str"":{""pre"":0,""str"":""proof""}}";
  "{""in"":68,""str"":{""pre"":0,""str"":""data""}}";
  "{""const"":{""name"":65,""us"":[]},""ie"":225}";
  "{""forallE"":{""binderInfo"":""default"",""body"":225,""name"":68,""type"":23},""ie"":226}";
  "{""forallE"":{""binderInfo"":""default"",""body"":226,""name"":67,""type"":216},""ie"":227}";
  "{""in"":69,""str"":{""pre"":65,""str"":""rec""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":53,""name"":8,""type"":225},""ie"":228}";
  "{""const"":{""name"":66,""us"":[]},""ie"":229}";
  "{""app"":{""arg"":10,""fn"":229},""ie"":230}";
  "{""app"":{""arg"":4,""fn"":230},""ie"":231}";
  "{""app"":{""arg"":231,""fn"":13},""ie"":232}";
  "{""forallE"":{""binderInfo"":""default"",""body"":232,""name"":68,""type"":23},""ie"":233}";
  "{""forallE"":{""binderInfo"":""default"",""body"":233,""name"":67,""type"":216},""ie"":234}";
  "{""forallE"":{""binderInfo"":""default"",""body"":15,""name"":8,""type"":225},""ie"":235}";
  "{""forallE"":{""binderInfo"":""default"",""body"":235,""name"":9,""type"":234},""ie"":236}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":236,""name"":7,""type"":228},""ie"":237}";
  "{""ie"":238,""lam"":{""binderInfo"":""default"",""body"":138,""name"":68,""type"":23}}";
  "{""ie"":239,""lam"":{""binderInfo"":""default"",""body"":238,""name"":67,""type"":216}}";
  "{""ie"":240,""lam"":{""binderInfo"":""default"",""body"":239,""name"":9,""type"":234}}";
  "{""ie"":241,""lam"":{""binderInfo"":""default"",""body"":240,""name"":7,""type"":228}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":65,""isUnsafe"":false,""levelParams"":[],""name"":66,""numFields"":2,""numParams"":0,""type"":227}],""recs"":[{""all"":[65],""isUnsafe"":false,""k"":false,""levelParams"":[],""name"":69,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":66,""nfields"":2,""rhs"":241}],""type"":237}],""types"":[{""all"":[65],""ctors"":[66],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":65,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":53}]}}";
  "{""in"":70,""str"":{""pre"":0,""str"":""projectProof""}}";
  "{""in"":71,""str"":{""pre"":0,""str"":""h""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":216,""name"":71,""type"":225},""ie"":242}";
  "{""const"":{""name"":69,""us"":[]},""ie"":243}";
  "{""in"":72,""num"":{""i"":3155617924,""pre"":53}}";
  "{""in"":73,""str"":{""pre"":72,""str"":""_hygCtx""}}";
  "{""in"":74,""str"":{""pre"":73,""str"":""_hyg""}}";
  "{""in"":75,""num"":{""i"":6,""pre"":74}}";
  "{""ie"":244,""lam"":{""binderInfo"":""default"",""body"":216,""name"":75,""type"":225}}";
  "{""app"":{""arg"":244,""fn"":243},""ie"":245}";
  "{""in"":76,""num"":{""i"":12,""pre"":74}}";
  "{""ie"":246,""lam"":{""binderInfo"":""default"",""body"":10,""name"":76,""type"":23}}";
  "{""ie"":247,""lam"":{""binderInfo"":""default"",""body"":246,""name"":67,""type"":216}}";
  "{""app"":{""arg"":247,""fn"":245},""ie"":248}";
  "{""app"":{""arg"":4,""fn"":248},""ie"":249}";
  "{""ie"":250,""lam"":{""binderInfo"":""default"",""body"":249,""name"":71,""type"":225}}";
  "{""thm"":{""all"":[70],""levelParams"":[],""name"":70,""type"":242,""value"":250}}";
  "{""in"":77,""str"":{""pre"":0,""str"":""IndexProof""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":53,""name"":24,""type"":23},""ie"":251}";
  "{""forallE"":{""binderInfo"":""default"",""body"":251,""name"":24,""type"":23},""ie"":252}";
  "{""in"":78,""str"":{""pre"":77,""str"":""mk""}}";
  "{""in"":79,""str"":{""pre"":0,""str"":""b""}}";
  "{""const"":{""name"":77,""us"":[]},""ie"":253}";
  "{""app"":{""arg"":4,""fn"":253},""ie"":254}";
  "{""app"":{""arg"":10,""fn"":254},""ie"":255}";
  "{""forallE"":{""binderInfo"":""default"",""body"":255,""name"":79,""type"":23},""ie"":256}";
  "{""forallE"":{""binderInfo"":""default"",""body"":256,""name"":20,""type"":23},""ie"":257}";
  "{""in"":80,""str"":{""pre"":77,""str"":""rec""}}";
  "{""app"":{""arg"":10,""fn"":253},""ie"":258}";
  "{""app"":{""arg"":4,""fn"":258},""ie"":259}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":8,""type"":259},""ie"":260}";
  "{""forallE"":{""binderInfo"":""default"",""body"":260,""name"":24,""type"":23},""ie"":261}";
  "{""forallE"":{""binderInfo"":""default"",""body"":261,""name"":24,""type"":23},""ie"":262}";
  "{""app"":{""arg"":10,""fn"":15},""ie"":263}";
  "{""const"":{""name"":78,""us"":[]},""ie"":264}";
  "{""app"":{""arg"":10,""fn"":264},""ie"":265}";
  "{""app"":{""arg"":4,""fn"":265},""ie"":266}";
  "{""app"":{""arg"":266,""fn"":263},""ie"":267}";
  "{""forallE"":{""binderInfo"":""default"",""body"":267,""name"":79,""type"":23},""ie"":268}";
  "{""forallE"":{""binderInfo"":""default"",""body"":268,""name"":20,""type"":23},""ie"":269}";
  "{""app"":{""arg"":13,""fn"":73},""ie"":270}";
  "{""app"":{""arg"":10,""fn"":270},""ie"":271}";
  "{""app"":{""arg"":4,""fn"":271},""ie"":272}";
  "{""forallE"":{""binderInfo"":""default"",""body"":272,""name"":8,""type"":259},""ie"":273}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":273,""name"":24,""type"":23},""ie"":274}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":274,""name"":24,""type"":23},""ie"":275}";
  "{""forallE"":{""binderInfo"":""default"",""body"":275,""name"":9,""type"":269},""ie"":276}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":276,""name"":7,""type"":262},""ie"":277}";
  "{""ie"":278,""lam"":{""binderInfo"":""default"",""body"":238,""name"":20,""type"":23}}";
  "{""ie"":279,""lam"":{""binderInfo"":""default"",""body"":278,""name"":9,""type"":269}}";
  "{""ie"":280,""lam"":{""binderInfo"":""default"",""body"":279,""name"":7,""type"":262}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":77,""isUnsafe"":false,""levelParams"":[],""name"":78,""numFields"":2,""numParams"":0,""type"":257}],""recs"":[{""all"":[77],""isUnsafe"":false,""k"":false,""levelParams"":[2],""name"":80,""numIndices"":2,""numMinors"":1,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":78,""nfields"":2,""rhs"":280}],""type"":277}],""types"":[{""all"":[77],""ctors"":[78],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":77,""numIndices"":2,""numNested"":0,""numParams"":0,""type"":252}]}}";
  "{""in"":81,""str"":{""pre"":0,""str"":""readIndex""}}";
  "{""in"":82,""str"":{""pre"":0,""str"":""m""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":23,""name"":71,""type"":259},""ie"":281}";
  "{""forallE"":{""binderInfo"":""default"",""body"":281,""name"":82,""type"":23},""ie"":282}";
  "{""forallE"":{""binderInfo"":""default"",""body"":282,""name"":13,""type"":23},""ie"":283}";
  "{""const"":{""name"":80,""us"":[2]},""ie"":284}";
  "{""in"":83,""num"":{""i"":450144557,""pre"":53}}";
  "{""in"":84,""str"":{""pre"":83,""str"":""_hygCtx""}}";
  "{""in"":85,""str"":{""pre"":84,""str"":""_hyg""}}";
  "{""in"":86,""num"":{""i"":11,""pre"":85}}";
  "{""in"":87,""num"":{""i"":13,""pre"":85}}";
  "{""in"":88,""num"":{""i"":15,""pre"":85}}";
  "{""ie"":285,""lam"":{""binderInfo"":""default"",""body"":23,""name"":88,""type"":259}}";
  "{""ie"":286,""lam"":{""binderInfo"":""default"",""body"":285,""name"":87,""type"":23}}";
  "{""ie"":287,""lam"":{""binderInfo"":""default"",""body"":286,""name"":86,""type"":23}}";
  "{""app"":{""arg"":287,""fn"":284},""ie"":288}";
  "{""in"":89,""num"":{""i"":22,""pre"":85}}";
  "{""ie"":289,""lam"":{""binderInfo"":""default"",""body"":4,""name"":79,""type"":23}}";
  "{""ie"":290,""lam"":{""binderInfo"":""default"",""body"":289,""name"":89,""type"":23}}";
  "{""app"":{""arg"":290,""fn"":288},""ie"":291}";
  "{""app"":{""arg"":13,""fn"":291},""ie"":292}";
  "{""app"":{""arg"":10,""fn"":292},""ie"":293}";
  "{""app"":{""arg"":4,""fn"":293},""ie"":294}";
  "{""ie"":295,""lam"":{""binderInfo"":""default"",""body"":294,""name"":71,""type"":259}}";
  "{""ie"":296,""lam"":{""binderInfo"":""default"",""body"":295,""name"":82,""type"":23}}";
  "{""ie"":297,""lam"":{""binderInfo"":""default"",""body"":296,""name"":13,""type"":23}}";
  "{""def"":{""all"":[81],""hints"":{""regular"":1},""levelParams"":[],""name"":81,""safety"":""safe"",""type"":283,""value"":297}}";
  "{""in"":90,""str"":{""pre"":0,""str"":""OfNat""}}";
  "{""in"":91,""str"":{""pre"":52,""str"":""Init""}}";
  "{""in"":92,""str"":{""pre"":91,""str"":""Prelude""}}";
  "{""in"":93,""num"":{""i"":1822880135,""pre"":92}}";
  "{""in"":94,""str"":{""pre"":93,""str"":""_hygCtx""}}";
  "{""in"":95,""str"":{""pre"":94,""str"":""_hyg""}}";
  "{""in"":96,""num"":{""i"":3,""pre"":95}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":117,""name"":96,""type"":23},""ie"":298}";
  "{""forallE"":{""binderInfo"":""default"",""body"":298,""name"":19,""type"":117},""ie"":299}";
  "{""in"":97,""str"":{""pre"":90,""str"":""mk""}}";
  "{""in"":98,""str"":{""pre"":0,""str"":""ofNat""}}";
  "{""const"":{""name"":90,""us"":[1]},""ie"":300}";
  "{""app"":{""arg"":13,""fn"":300},""ie"":301}";
  "{""app"":{""arg"":10,""fn"":301},""ie"":302}";
  "{""forallE"":{""binderInfo"":""default"",""body"":302,""name"":98,""type"":10},""ie"":303}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":303,""name"":96,""type"":23},""ie"":304}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":304,""name"":19,""type"":117},""ie"":305}";
  "{""in"":99,""str"":{""pre"":90,""str"":""rec""}}";
  "{""app"":{""arg"":10,""fn"":300},""ie"":306}";
  "{""app"":{""arg"":4,""fn"":306},""ie"":307}";
  "{""forallE"":{""binderInfo"":""default"",""body"":7,""name"":8,""type"":307},""ie"":308}";
  "{""const"":{""name"":97,""us"":[1]},""ie"":309}";
  "{""app"":{""arg"":28,""fn"":309},""ie"":310}";
  "{""app"":{""arg"":13,""fn"":310},""ie"":311}";
  "{""app"":{""arg"":4,""fn"":311},""ie"":312}";
  "{""app"":{""arg"":312,""fn"":10},""ie"":313}";
  "{""forallE"":{""binderInfo"":""default"",""body"":313,""name"":98,""type"":13},""ie"":314}";
  "{""app"":{""arg"":28,""fn"":300},""ie"":315}";
  "{""app"":{""arg"":13,""fn"":315},""ie"":316}";
  "{""forallE"":{""binderInfo"":""default"",""body"":15,""name"":8,""type"":316},""ie"":317}";
  "{""forallE"":{""binderInfo"":""default"",""body"":317,""name"":9,""type"":314},""ie"":318}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":318,""name"":7,""type"":308},""ie"":319}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":319,""name"":96,""type"":23},""ie"":320}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":320,""name"":19,""type"":117},""ie"":321}";
  "{""ie"":322,""lam"":{""binderInfo"":""default"",""body"":42,""name"":98,""type"":28}}";
  "{""ie"":323,""lam"":{""binderInfo"":""default"",""body"":322,""name"":9,""type"":314}}";
  "{""ie"":324,""lam"":{""binderInfo"":""default"",""body"":323,""name"":7,""type"":308}}";
  "{""ie"":325,""lam"":{""binderInfo"":""default"",""body"":324,""name"":96,""type"":23}}";
  "{""ie"":326,""lam"":{""binderInfo"":""default"",""body"":325,""name"":19,""type"":117}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":90,""isUnsafe"":false,""levelParams"":[2],""name"":97,""numFields"":1,""numParams"":2,""type"":305}],""recs"":[{""all"":[90],""isUnsafe"":false,""k"":false,""levelParams"":[6,2],""name"":99,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":2,""rules"":[{""ctor"":97,""nfields"":1,""rhs"":326}],""type"":321}],""types"":[{""all"":[90],""ctors"":[97],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[2],""name"":90,""numIndices"":0,""numNested"":0,""numParams"":2,""type"":299}]}}";
  "{""in"":100,""str"":{""pre"":90,""str"":""ofNat""}}";
  "{""forallE"":{""binderInfo"":""instImplicit"",""body"":13,""name"":39,""type"":307},""ie"":327}";
  "{""forallE"":{""binderInfo"":""default"",""body"":327,""name"":96,""type"":23},""ie"":328}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":328,""name"":19,""type"":117},""ie"":329}";
  "{""ie"":330,""proj"":{""idx"":0,""struct"":4,""typeName"":90}}";
  "{""ie"":331,""lam"":{""binderInfo"":""instImplicit"",""body"":330,""name"":39,""type"":307}}";
  "{""ie"":332,""lam"":{""binderInfo"":""default"",""body"":331,""name"":96,""type"":23}}";
  "{""ie"":333,""lam"":{""binderInfo"":""default"",""body"":332,""name"":19,""type"":117}}";
  "{""def"":{""all"":[100],""hints"":""abbrev"",""levelParams"":[2],""name"":100,""safety"":""safe"",""type"":329,""value"":333}}";
  "{""in"":101,""str"":{""pre"":0,""str"":""instOfNatNat""}}";
  "{""const"":{""name"":90,""us"":[0]},""ie"":334}";
  "{""app"":{""arg"":23,""fn"":334},""ie"":335}";
  "{""app"":{""arg"":4,""fn"":335},""ie"":336}";
  "{""forallE"":{""binderInfo"":""default"",""body"":336,""name"":13,""type"":23},""ie"":337}";
  "{""const"":{""name"":97,""us"":[0]},""ie"":338}";
  "{""app"":{""arg"":23,""fn"":338},""ie"":339}";
  "{""app"":{""arg"":4,""fn"":339},""ie"":340}";
  "{""app"":{""arg"":4,""fn"":340},""ie"":341}";
  "{""ie"":342,""lam"":{""binderInfo"":""default"",""body"":341,""name"":13,""type"":23}}";
  "{""def"":{""all"":[101],""hints"":{""regular"":1},""levelParams"":[],""name"":101,""safety"":""safe"",""type"":337,""value"":342}}";
  "{""in"":102,""str"":{""pre"":0,""str"":""readIndexMk""}}";
  "{""app"":{""arg"":23,""fn"":102},""ie"":343}";
  "{""const"":{""name"":81,""us"":[]},""ie"":344}";
  "{""const"":{""name"":100,""us"":[0]},""ie"":345}";
  "{""app"":{""arg"":23,""fn"":345},""ie"":346}";
  "{""ie"":347,""natVal"":""2""}";
  "{""app"":{""arg"":347,""fn"":346},""ie"":348}";
  "{""const"":{""name"":101,""us"":[]},""ie"":349}";
  "{""app"":{""arg"":347,""fn"":349},""ie"":350}";
  "{""app"":{""arg"":350,""fn"":348},""ie"":351}";
  "{""app"":{""arg"":351,""fn"":344},""ie"":352}";
  "{""ie"":353,""natVal"":""3""}";
  "{""app"":{""arg"":353,""fn"":346},""ie"":354}";
  "{""app"":{""arg"":353,""fn"":349},""ie"":355}";
  "{""app"":{""arg"":355,""fn"":354},""ie"":356}";
  "{""app"":{""arg"":356,""fn"":352},""ie"":357}";
  "{""app"":{""arg"":356,""fn"":264},""ie"":358}";
  "{""app"":{""arg"":351,""fn"":358},""ie"":359}";
  "{""app"":{""arg"":359,""fn"":357},""ie"":360}";
  "{""app"":{""arg"":360,""fn"":343},""ie"":361}";
  "{""app"":{""arg"":351,""fn"":361},""ie"":362}";
  "{""app"":{""arg"":23,""fn"":109},""ie"":363}";
  "{""app"":{""arg"":360,""fn"":363},""ie"":364}";
  "{""thm"":{""all"":[102],""levelParams"":[],""name"":102,""type"":362,""value"":364}}"
].

Definition quot_import : list string := [
  "{""meta"":{""exporter"":{""name"":""lean4export"",""version"":""3.1.0""},""format"":{""version"":""3.1.0""},""lean"":{""githash"":""5045d0056413266e57c625dcd7c365b10e377c52"",""version"":""4.34.1""}}}";
  "{""in"":1,""str"":{""pre"":0,""str"":""Eq""}}";
  "{""in"":2,""str"":{""pre"":0,""str"":""u_1""}}";
  "{""il"":1,""param"":2}";
  "{""in"":3,""str"":{""pre"":0,""str"":""α""}}";
  "{""ie"":0,""sort"":1}";
  "{""in"":4,""str"":{""pre"":0,""str"":""a""}}";
  "{""in"":5,""str"":{""pre"":4,""str"":""_@""}}";
  "{""in"":6,""str"":{""pre"":5,""str"":""_internal""}}";
  "{""in"":7,""str"":{""pre"":6,""str"":""_hyg""}}";
  "{""in"":8,""num"":{""i"":0,""pre"":7}}";
  "{""bvar"":0,""ie"":1}";
  "{""bvar"":1,""ie"":2}";
  "{""ie"":3,""sort"":0}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":8,""type"":2},""ie"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":4,""name"":8,""type"":1},""ie"":5}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":5,""name"":3,""type"":0},""ie"":6}";
  "{""in"":9,""str"":{""pre"":1,""str"":""refl""}}";
  "{""const"":{""name"":1,""us"":[1]},""ie"":7}";
  "{""app"":{""arg"":2,""fn"":7},""ie"":8}";
  "{""app"":{""arg"":1,""fn"":8},""ie"":9}";
  "{""app"":{""arg"":1,""fn"":9},""ie"":10}";
  "{""forallE"":{""binderInfo"":""default"",""body"":10,""name"":4,""type"":1},""ie"":11}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":11,""name"":3,""type"":0},""ie"":12}";
  "{""in"":10,""str"":{""pre"":1,""str"":""rec""}}";
  "{""in"":11,""str"":{""pre"":0,""str"":""u""}}";
  "{""il"":2,""param"":11}";
  "{""in"":12,""str"":{""pre"":0,""str"":""motive""}}";
  "{""in"":13,""str"":{""pre"":0,""str"":""t""}}";
  "{""bvar"":2,""ie"":13}";
  "{""app"":{""arg"":13,""fn"":7},""ie"":14}";
  "{""app"":{""arg"":2,""fn"":14},""ie"":15}";
  "{""app"":{""arg"":1,""fn"":15},""ie"":16}";
  "{""ie"":17,""sort"":2}";
  "{""forallE"":{""binderInfo"":""default"",""body"":17,""name"":13,""type"":16},""ie"":18}";
  "{""forallE"":{""binderInfo"":""default"",""body"":18,""name"":8,""type"":2},""ie"":19}";
  "{""in"":14,""str"":{""pre"":0,""str"":""refl""}}";
  "{""app"":{""arg"":2,""fn"":1},""ie"":20}";
  "{""const"":{""name"":9,""us"":[1]},""ie"":21}";
  "{""app"":{""arg"":13,""fn"":21},""ie"":22}";
  "{""app"":{""arg"":2,""fn"":22},""ie"":23}";
  "{""app"":{""arg"":23,""fn"":20},""ie"":24}";
  "{""bvar"":3,""ie"":25}";
  "{""bvar"":4,""ie"":26}";
  "{""app"":{""arg"":26,""fn"":7},""ie"":27}";
  "{""app"":{""arg"":25,""fn"":27},""ie"":28}";
  "{""app"":{""arg"":1,""fn"":28},""ie"":29}";
  "{""app"":{""arg"":2,""fn"":25},""ie"":30}";
  "{""app"":{""arg"":1,""fn"":30},""ie"":31}";
  "{""forallE"":{""binderInfo"":""default"",""body"":31,""name"":13,""type"":29},""ie"":32}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":32,""name"":8,""type"":25},""ie"":33}";
  "{""forallE"":{""binderInfo"":""default"",""body"":33,""name"":14,""type"":24},""ie"":34}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":34,""name"":12,""type"":19},""ie"":35}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":35,""name"":8,""type"":1},""ie"":36}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":36,""name"":3,""type"":0},""ie"":37}";
  "{""ie"":38,""lam"":{""binderInfo"":""default"",""body"":1,""name"":14,""type"":24}}";
  "{""ie"":39,""lam"":{""binderInfo"":""default"",""body"":38,""name"":12,""type"":19}}";
  "{""ie"":40,""lam"":{""binderInfo"":""default"",""body"":39,""name"":8,""type"":1}}";
  "{""ie"":41,""lam"":{""binderInfo"":""implicit"",""body"":40,""name"":3,""type"":0}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":1,""isUnsafe"":false,""levelParams"":[2],""name"":9,""numFields"":0,""numParams"":2,""type"":12}],""recs"":[{""all"":[1],""isUnsafe"":false,""k"":true,""levelParams"":[11,2],""name"":10,""numIndices"":1,""numMinors"":1,""numMotives"":1,""numParams"":2,""rules"":[{""ctor"":9,""nfields"":0,""rhs"":41}],""type"":37}],""types"":[{""all"":[1],""ctors"":[9],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[2],""name"":1,""numIndices"":1,""numNested"":0,""numParams"":2,""type"":6}]}}";
  "{""in"":15,""str"":{""pre"":0,""str"":""Quot""}}";
  "{""in"":16,""str"":{""pre"":0,""str"":""r""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":17,""name"":16,""type"":5},""ie"":42}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":42,""name"":3,""type"":17},""ie"":43}";
  "{""quot"":{""kind"":""type"",""levelParams"":[11],""name"":15,""type"":43}}";
  "{""in"":17,""str"":{""pre"":15,""str"":""mk""}}";
  "{""const"":{""name"":15,""us"":[2]},""ie"":44}";
  "{""app"":{""arg"":13,""fn"":44},""ie"":45}";
  "{""app"":{""arg"":2,""fn"":45},""ie"":46}";
  "{""forallE"":{""binderInfo"":""default"",""body"":46,""name"":4,""type"":2},""ie"":47}";
  "{""forallE"":{""binderInfo"":""default"",""body"":47,""name"":16,""type"":5},""ie"":48}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":48,""name"":3,""type"":17},""ie"":49}";
  "{""quot"":{""kind"":""ctor"",""levelParams"":[11],""name"":17,""type"":49}}";
  "{""in"":18,""str"":{""pre"":15,""str"":""lift""}}";
  "{""in"":19,""str"":{""pre"":0,""str"":""v""}}";
  "{""il"":3,""param"":19}";
  "{""in"":20,""str"":{""pre"":0,""str"":""β""}}";
  "{""ie"":50,""sort"":3}";
  "{""in"":21,""str"":{""pre"":0,""str"":""f""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":2,""name"":4,""type"":13},""ie"":51}";
  "{""in"":22,""str"":{""pre"":0,""str"":""b""}}";
  "{""app"":{""arg"":2,""fn"":26},""ie"":52}";
  "{""app"":{""arg"":1,""fn"":52},""ie"":53}";
  "{""const"":{""name"":1,""us"":[3]},""ie"":54}";
  "{""app"":{""arg"":26,""fn"":54},""ie"":55}";
  "{""app"":{""arg"":13,""fn"":25},""ie"":56}";
  "{""app"":{""arg"":56,""fn"":55},""ie"":57}";
  "{""app"":{""arg"":30,""fn"":57},""ie"":58}";
  "{""forallE"":{""binderInfo"":""default"",""body"":58,""name"":4,""type"":53},""ie"":59}";
  "{""forallE"":{""binderInfo"":""default"",""body"":59,""name"":22,""type"":26},""ie"":60}";
  "{""forallE"":{""binderInfo"":""default"",""body"":60,""name"":4,""type"":25},""ie"":61}";
  "{""app"":{""arg"":26,""fn"":44},""ie"":62}";
  "{""app"":{""arg"":25,""fn"":62},""ie"":63}";
  "{""forallE"":{""binderInfo"":""default"",""body"":25,""name"":4,""type"":63},""ie"":64}";
  "{""forallE"":{""binderInfo"":""default"",""body"":64,""name"":4,""type"":61},""ie"":65}";
  "{""forallE"":{""binderInfo"":""default"",""body"":65,""name"":21,""type"":51},""ie"":66}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":66,""name"":20,""type"":50},""ie"":67}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":67,""name"":16,""type"":5},""ie"":68}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":68,""name"":3,""type"":17},""ie"":69}";
  "{""quot"":{""kind"":""lift"",""levelParams"":[11,19],""name"":18,""type"":69}}";
  "{""in"":23,""str"":{""pre"":15,""str"":""ind""}}";
  "{""app"":{""arg"":2,""fn"":44},""ie"":70}";
  "{""app"":{""arg"":1,""fn"":70},""ie"":71}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":4,""type"":71},""ie"":72}";
  "{""in"":24,""str"":{""pre"":0,""str"":""mk""}}";
  "{""const"":{""name"":17,""us"":[2]},""ie"":73}";
  "{""app"":{""arg"":25,""fn"":73},""ie"":74}";
  "{""app"":{""arg"":13,""fn"":74},""ie"":75}";
  "{""app"":{""arg"":1,""fn"":75},""ie"":76}";
  "{""app"":{""arg"":76,""fn"":2},""ie"":77}";
  "{""forallE"":{""binderInfo"":""default"",""body"":77,""name"":4,""type"":13},""ie"":78}";
  "{""in"":25,""str"":{""pre"":0,""str"":""q""}}";
  "{""app"":{""arg"":25,""fn"":44},""ie"":79}";
  "{""app"":{""arg"":13,""fn"":79},""ie"":80}";
  "{""app"":{""arg"":1,""fn"":13},""ie"":81}";
  "{""forallE"":{""binderInfo"":""default"",""body"":81,""name"":25,""type"":80},""ie"":82}";
  "{""forallE"":{""binderInfo"":""default"",""body"":82,""name"":24,""type"":78},""ie"":83}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":83,""name"":20,""type"":72},""ie"":84}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":84,""name"":16,""type"":5},""ie"":85}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":85,""name"":3,""type"":17},""ie"":86}";
  "{""quot"":{""kind"":""ind"",""levelParams"":[11],""name"":23,""type"":86}}";
  "{""in"":26,""str"":{""pre"":0,""str"":""Nat""}}";
  "{""il"":4,""succ"":0}";
  "{""ie"":87,""sort"":4}";
  "{""in"":27,""str"":{""pre"":26,""str"":""zero""}}";
  "{""in"":28,""str"":{""pre"":26,""str"":""succ""}}";
  "{""const"":{""name"":26,""us"":[]},""ie"":88}";
  "{""in"":29,""str"":{""pre"":0,""str"":""n""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":88,""name"":29,""type"":88},""ie"":89}";
  "{""in"":30,""str"":{""pre"":26,""str"":""rec""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":17,""name"":13,""type"":88},""ie"":90}";
  "{""in"":31,""str"":{""pre"":0,""str"":""zero""}}";
  "{""const"":{""name"":27,""us"":[]},""ie"":91}";
  "{""app"":{""arg"":91,""fn"":1},""ie"":92}";
  "{""in"":32,""str"":{""pre"":0,""str"":""succ""}}";
  "{""in"":33,""str"":{""pre"":0,""str"":""n_ih""}}";
  "{""const"":{""name"":28,""us"":[]},""ie"":93}";
  "{""app"":{""arg"":2,""fn"":93},""ie"":94}";
  "{""app"":{""arg"":94,""fn"":25},""ie"":95}";
  "{""forallE"":{""binderInfo"":""default"",""body"":95,""name"":33,""type"":81},""ie"":96}";
  "{""forallE"":{""binderInfo"":""default"",""body"":96,""name"":29,""type"":88},""ie"":97}";
  "{""app"":{""arg"":1,""fn"":25},""ie"":98}";
  "{""forallE"":{""binderInfo"":""default"",""body"":98,""name"":13,""type"":88},""ie"":99}";
  "{""forallE"":{""binderInfo"":""default"",""body"":99,""name"":32,""type"":97},""ie"":100}";
  "{""forallE"":{""binderInfo"":""default"",""body"":100,""name"":31,""type"":92},""ie"":101}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":101,""name"":12,""type"":90},""ie"":102}";
  "{""ie"":103,""lam"":{""binderInfo"":""default"",""body"":2,""name"":32,""type"":97}}";
  "{""ie"":104,""lam"":{""binderInfo"":""default"",""body"":103,""name"":31,""type"":92}}";
  "{""ie"":105,""lam"":{""binderInfo"":""default"",""body"":104,""name"":12,""type"":90}}";
  "{""app"":{""arg"":1,""fn"":2},""ie"":106}";
  "{""const"":{""name"":30,""us"":[2]},""ie"":107}";
  "{""app"":{""arg"":25,""fn"":107},""ie"":108}";
  "{""app"":{""arg"":13,""fn"":108},""ie"":109}";
  "{""app"":{""arg"":2,""fn"":109},""ie"":110}";
  "{""app"":{""arg"":1,""fn"":110},""ie"":111}";
  "{""app"":{""arg"":111,""fn"":106},""ie"":112}";
  "{""ie"":113,""lam"":{""binderInfo"":""default"",""body"":112,""name"":29,""type"":88}}";
  "{""ie"":114,""lam"":{""binderInfo"":""default"",""body"":113,""name"":32,""type"":97}}";
  "{""ie"":115,""lam"":{""binderInfo"":""default"",""body"":114,""name"":31,""type"":92}}";
  "{""ie"":116,""lam"":{""binderInfo"":""default"",""body"":115,""name"":12,""type"":90}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":26,""isUnsafe"":false,""levelParams"":[],""name"":27,""numFields"":0,""numParams"":0,""type"":88},{""cidx"":1,""induct"":26,""isUnsafe"":false,""levelParams"":[],""name"":28,""numFields"":1,""numParams"":0,""type"":89}],""recs"":[{""all"":[26],""isUnsafe"":false,""k"":false,""levelParams"":[11],""name"":30,""numIndices"":0,""numMinors"":2,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":27,""nfields"":0,""rhs"":105},{""ctor"":28,""nfields"":1,""rhs"":116}],""type"":102}],""types"":[{""all"":[26],""ctors"":[27,28],""isRec"":true,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":26,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":87}]}}";
  "{""in"":34,""str"":{""pre"":0,""str"":""natRelation""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":22,""type"":88},""ie"":117}";
  "{""forallE"":{""binderInfo"":""default"",""body"":117,""name"":4,""type"":88},""ie"":118}";
  "{""const"":{""name"":1,""us"":[4]},""ie"":119}";
  "{""app"":{""arg"":88,""fn"":119},""ie"":120}";
  "{""app"":{""arg"":2,""fn"":120},""ie"":121}";
  "{""app"":{""arg"":1,""fn"":121},""ie"":122}";
  "{""ie"":123,""lam"":{""binderInfo"":""default"",""body"":122,""name"":22,""type"":88}}";
  "{""ie"":124,""lam"":{""binderInfo"":""default"",""body"":123,""name"":4,""type"":88}}";
  "{""def"":{""all"":[34],""hints"":{""regular"":1},""levelParams"":[],""name"":34,""safety"":""safe"",""type"":118,""value"":124}}";
  "{""in"":35,""str"":{""pre"":0,""str"":""liftTypeType""}}";
  "{""const"":{""name"":15,""us"":[4]},""ie"":125}";
  "{""app"":{""arg"":88,""fn"":125},""ie"":126}";
  "{""const"":{""name"":34,""us"":[]},""ie"":127}";
  "{""app"":{""arg"":127,""fn"":126},""ie"":128}";
  "{""forallE"":{""binderInfo"":""default"",""body"":88,""name"":25,""type"":128},""ie"":129}";
  "{""const"":{""name"":18,""us"":[4,4]},""ie"":130}";
  "{""app"":{""arg"":88,""fn"":130},""ie"":131}";
  "{""app"":{""arg"":120,""fn"":131},""ie"":132}";
  "{""app"":{""arg"":88,""fn"":132},""ie"":133}";
  "{""ie"":134,""lam"":{""binderInfo"":""default"",""body"":1,""name"":29,""type"":88}}";
  "{""app"":{""arg"":134,""fn"":133},""ie"":135}";
  "{""in"":36,""str"":{""pre"":0,""str"":""x""}}";
  "{""in"":37,""str"":{""pre"":36,""str"":""_@""}}";
  "{""in"":38,""str"":{""pre"":37,""str"":""QuotImport""}}";
  "{""in"":39,""num"":{""i"":904841019,""pre"":38}}";
  "{""in"":40,""str"":{""pre"":39,""str"":""_hygCtx""}}";
  "{""in"":41,""str"":{""pre"":40,""str"":""_hyg""}}";
  "{""in"":42,""num"":{""i"":16,""pre"":41}}";
  "{""in"":43,""num"":{""i"":18,""pre"":41}}";
  "{""in"":44,""str"":{""pre"":0,""str"":""h""}}";
  "{""ie"":136,""lam"":{""binderInfo"":""default"",""body"":1,""name"":44,""type"":122}}";
  "{""ie"":137,""lam"":{""binderInfo"":""default"",""body"":136,""name"":43,""type"":88}}";
  "{""ie"":138,""lam"":{""binderInfo"":""default"",""body"":137,""name"":42,""type"":88}}";
  "{""app"":{""arg"":138,""fn"":135},""ie"":139}";
  "{""app"":{""arg"":1,""fn"":139},""ie"":140}";
  "{""ie"":141,""lam"":{""binderInfo"":""default"",""body"":140,""name"":25,""type"":128}}";
  "{""def"":{""all"":[35],""hints"":{""regular"":2},""levelParams"":[],""name"":35,""safety"":""safe"",""type"":129,""value"":141}}";
  "{""in"":45,""str"":{""pre"":0,""str"":""True""}}";
  "{""in"":46,""str"":{""pre"":45,""str"":""intro""}}";
  "{""const"":{""name"":45,""us"":[]},""ie"":142}";
  "{""in"":47,""str"":{""pre"":45,""str"":""rec""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":17,""name"":13,""type"":142},""ie"":143}";
  "{""in"":48,""str"":{""pre"":0,""str"":""intro""}}";
  "{""const"":{""name"":46,""us"":[]},""ie"":144}";
  "{""app"":{""arg"":144,""fn"":1},""ie"":145}";
  "{""forallE"":{""binderInfo"":""default"",""body"":81,""name"":13,""type"":142},""ie"":146}";
  "{""forallE"":{""binderInfo"":""default"",""body"":146,""name"":48,""type"":145},""ie"":147}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":147,""name"":12,""type"":143},""ie"":148}";
  "{""ie"":149,""lam"":{""binderInfo"":""default"",""body"":1,""name"":48,""type"":145}}";
  "{""ie"":150,""lam"":{""binderInfo"":""default"",""body"":149,""name"":12,""type"":143}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":45,""isUnsafe"":false,""levelParams"":[],""name"":46,""numFields"":0,""numParams"":0,""type"":142}],""recs"":[{""all"":[45],""isUnsafe"":false,""k"":true,""levelParams"":[11],""name"":47,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":46,""nfields"":0,""rhs"":150}],""type"":148}],""types"":[{""all"":[45],""ctors"":[46],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[],""name"":45,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":3}]}}";
  "{""in"":49,""str"":{""pre"":0,""str"":""rfl""}}";
  "{""const"":{""name"":1,""us"":[2]},""ie"":151}";
  "{""app"":{""arg"":2,""fn"":151},""ie"":152}";
  "{""app"":{""arg"":1,""fn"":152},""ie"":153}";
  "{""app"":{""arg"":1,""fn"":153},""ie"":154}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":154,""name"":4,""type"":1},""ie"":155}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":155,""name"":3,""type"":17},""ie"":156}";
  "{""const"":{""name"":9,""us"":[2]},""ie"":157}";
  "{""app"":{""arg"":2,""fn"":157},""ie"":158}";
  "{""app"":{""arg"":1,""fn"":158},""ie"":159}";
  "{""ie"":160,""lam"":{""binderInfo"":""implicit"",""body"":159,""name"":4,""type"":1}}";
  "{""ie"":161,""lam"":{""binderInfo"":""implicit"",""body"":160,""name"":3,""type"":17}}";
  "{""def"":{""all"":[49],""hints"":{""regular"":1},""levelParams"":[11],""name"":49,""safety"":""safe"",""type"":156,""value"":161}}";
  "{""in"":50,""str"":{""pre"":0,""str"":""liftTypeProp""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":142,""name"":25,""type"":128},""ie"":162}";
  "{""const"":{""name"":18,""us"":[4,0]},""ie"":163}";
  "{""app"":{""arg"":88,""fn"":163},""ie"":164}";
  "{""app"":{""arg"":127,""fn"":164},""ie"":165}";
  "{""app"":{""arg"":142,""fn"":165},""ie"":166}";
  "{""in"":51,""num"":{""i"":2133679870,""pre"":38}}";
  "{""in"":52,""str"":{""pre"":51,""str"":""_hygCtx""}}";
  "{""in"":53,""str"":{""pre"":52,""str"":""_hyg""}}";
  "{""in"":54,""num"":{""i"":10,""pre"":53}}";
  "{""ie"":167,""lam"":{""binderInfo"":""default"",""body"":144,""name"":54,""type"":88}}";
  "{""app"":{""arg"":167,""fn"":166},""ie"":168}";
  "{""in"":55,""num"":{""i"":17,""pre"":53}}";
  "{""in"":56,""num"":{""i"":19,""pre"":53}}";
  "{""in"":57,""num"":{""i"":21,""pre"":53}}";
  "{""app"":{""arg"":2,""fn"":127},""ie"":169}";
  "{""app"":{""arg"":1,""fn"":169},""ie"":170}";
  "{""const"":{""name"":49,""us"":[0]},""ie"":171}";
  "{""app"":{""arg"":142,""fn"":171},""ie"":172}";
  "{""app"":{""arg"":144,""fn"":172},""ie"":173}";
  "{""ie"":174,""lam"":{""binderInfo"":""default"",""body"":173,""name"":57,""type"":170}}";
  "{""ie"":175,""lam"":{""binderInfo"":""default"",""body"":174,""name"":56,""type"":88}}";
  "{""ie"":176,""lam"":{""binderInfo"":""default"",""body"":175,""name"":55,""type"":88}}";
  "{""app"":{""arg"":176,""fn"":168},""ie"":177}";
  "{""app"":{""arg"":1,""fn"":177},""ie"":178}";
  "{""ie"":179,""lam"":{""binderInfo"":""default"",""body"":178,""name"":25,""type"":128}}";
  "{""thm"":{""all"":[50],""levelParams"":[],""name"":50,""type"":162,""value"":179}}";
  "{""in"":58,""str"":{""pre"":0,""str"":""proofRelation""}}";
  "{""in"":59,""num"":{""i"":1488708619,""pre"":38}}";
  "{""in"":60,""str"":{""pre"":59,""str"":""_hygCtx""}}";
  "{""in"":61,""str"":{""pre"":60,""str"":""_hyg""}}";
  "{""in"":62,""num"":{""i"":2,""pre"":61}}";
  "{""in"":63,""num"":{""i"":3,""pre"":61}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":3,""name"":63,""type"":142},""ie"":180}";
  "{""forallE"":{""binderInfo"":""default"",""body"":180,""name"":62,""type"":142},""ie"":181}";
  "{""ie"":182,""lam"":{""binderInfo"":""default"",""body"":142,""name"":63,""type"":142}}";
  "{""ie"":183,""lam"":{""binderInfo"":""default"",""body"":182,""name"":62,""type"":142}}";
  "{""def"":{""all"":[58],""hints"":{""regular"":1},""levelParams"":[],""name"":58,""safety"":""safe"",""type"":181,""value"":183}}";
  "{""in"":64,""str"":{""pre"":0,""str"":""OfNat""}}";
  "{""il"":5,""succ"":2}";
  "{""ie"":184,""sort"":5}";
  "{""in"":65,""str"":{""pre"":37,""str"":""Init""}}";
  "{""in"":66,""str"":{""pre"":65,""str"":""Prelude""}}";
  "{""in"":67,""num"":{""i"":1822880135,""pre"":66}}";
  "{""in"":68,""str"":{""pre"":67,""str"":""_hygCtx""}}";
  "{""in"":69,""str"":{""pre"":68,""str"":""_hyg""}}";
  "{""in"":70,""num"":{""i"":3,""pre"":69}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":184,""name"":70,""type"":88},""ie"":185}";
  "{""forallE"":{""binderInfo"":""default"",""body"":185,""name"":3,""type"":184},""ie"":186}";
  "{""in"":71,""str"":{""pre"":64,""str"":""mk""}}";
  "{""in"":72,""str"":{""pre"":0,""str"":""ofNat""}}";
  "{""const"":{""name"":64,""us"":[2]},""ie"":187}";
  "{""app"":{""arg"":13,""fn"":187},""ie"":188}";
  "{""app"":{""arg"":2,""fn"":188},""ie"":189}";
  "{""forallE"":{""binderInfo"":""default"",""body"":189,""name"":72,""type"":2},""ie"":190}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":190,""name"":70,""type"":88},""ie"":191}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":191,""name"":3,""type"":184},""ie"":192}";
  "{""in"":73,""str"":{""pre"":64,""str"":""rec""}}";
  "{""app"":{""arg"":2,""fn"":187},""ie"":193}";
  "{""app"":{""arg"":1,""fn"":193},""ie"":194}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":13,""type"":194},""ie"":195}";
  "{""const"":{""name"":71,""us"":[2]},""ie"":196}";
  "{""app"":{""arg"":25,""fn"":196},""ie"":197}";
  "{""app"":{""arg"":13,""fn"":197},""ie"":198}";
  "{""app"":{""arg"":1,""fn"":198},""ie"":199}";
  "{""app"":{""arg"":199,""fn"":2},""ie"":200}";
  "{""forallE"":{""binderInfo"":""default"",""body"":200,""name"":72,""type"":13},""ie"":201}";
  "{""app"":{""arg"":25,""fn"":187},""ie"":202}";
  "{""app"":{""arg"":13,""fn"":202},""ie"":203}";
  "{""forallE"":{""binderInfo"":""default"",""body"":81,""name"":13,""type"":203},""ie"":204}";
  "{""forallE"":{""binderInfo"":""default"",""body"":204,""name"":24,""type"":201},""ie"":205}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":205,""name"":12,""type"":195},""ie"":206}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":206,""name"":70,""type"":88},""ie"":207}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":207,""name"":3,""type"":184},""ie"":208}";
  "{""ie"":209,""lam"":{""binderInfo"":""default"",""body"":106,""name"":72,""type"":25}}";
  "{""ie"":210,""lam"":{""binderInfo"":""default"",""body"":209,""name"":24,""type"":201}}";
  "{""ie"":211,""lam"":{""binderInfo"":""default"",""body"":210,""name"":12,""type"":195}}";
  "{""ie"":212,""lam"":{""binderInfo"":""default"",""body"":211,""name"":70,""type"":88}}";
  "{""ie"":213,""lam"":{""binderInfo"":""default"",""body"":212,""name"":3,""type"":184}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":64,""isUnsafe"":false,""levelParams"":[11],""name"":71,""numFields"":1,""numParams"":2,""type"":192}],""recs"":[{""all"":[64],""isUnsafe"":false,""k"":false,""levelParams"":[2,11],""name"":73,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":2,""rules"":[{""ctor"":71,""nfields"":1,""rhs"":213}],""type"":208}],""types"":[{""all"":[64],""ctors"":[71],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[11],""name"":64,""numIndices"":0,""numNested"":0,""numParams"":2,""type"":186}]}}";
  "{""in"":74,""str"":{""pre"":64,""str"":""ofNat""}}";
  "{""in"":75,""str"":{""pre"":0,""str"":""self""}}";
  "{""forallE"":{""binderInfo"":""instImplicit"",""body"":13,""name"":75,""type"":194},""ie"":214}";
  "{""forallE"":{""binderInfo"":""default"",""body"":214,""name"":70,""type"":88},""ie"":215}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":215,""name"":3,""type"":184},""ie"":216}";
  "{""ie"":217,""proj"":{""idx"":0,""struct"":1,""typeName"":64}}";
  "{""ie"":218,""lam"":{""binderInfo"":""instImplicit"",""body"":217,""name"":75,""type"":194}}";
  "{""ie"":219,""lam"":{""binderInfo"":""default"",""body"":218,""name"":70,""type"":88}}";
  "{""ie"":220,""lam"":{""binderInfo"":""default"",""body"":219,""name"":3,""type"":184}}";
  "{""def"":{""all"":[74],""hints"":""abbrev"",""levelParams"":[11],""name"":74,""safety"":""safe"",""type"":216,""value"":220}}";
  "{""in"":76,""str"":{""pre"":0,""str"":""instOfNatNat""}}";
  "{""const"":{""name"":64,""us"":[0]},""ie"":221}";
  "{""app"":{""arg"":88,""fn"":221},""ie"":222}";
  "{""app"":{""arg"":1,""fn"":222},""ie"":223}";
  "{""forallE"":{""binderInfo"":""default"",""body"":223,""name"":29,""type"":88},""ie"":224}";
  "{""const"":{""name"":71,""us"":[0]},""ie"":225}";
  "{""app"":{""arg"":88,""fn"":225},""ie"":226}";
  "{""app"":{""arg"":1,""fn"":226},""ie"":227}";
  "{""app"":{""arg"":1,""fn"":227},""ie"":228}";
  "{""ie"":229,""lam"":{""binderInfo"":""default"",""body"":228,""name"":29,""type"":88}}";
  "{""def"":{""all"":[76],""hints"":{""regular"":1},""levelParams"":[],""name"":76,""safety"":""safe"",""type"":224,""value"":229}}";
  "{""in"":77,""str"":{""pre"":0,""str"":""liftPropType""}}";
  "{""in"":78,""str"":{""pre"":77,""str"":""_proof_1""}}";
  "{""in"":79,""num"":{""i"":2790921093,""pre"":38}}";
  "{""in"":80,""str"":{""pre"":79,""str"":""_hygCtx""}}";
  "{""in"":81,""str"":{""pre"":80,""str"":""_hyg""}}";
  "{""in"":82,""num"":{""i"":17,""pre"":81}}";
  "{""in"":83,""num"":{""i"":19,""pre"":81}}";
  "{""in"":84,""num"":{""i"":21,""pre"":81}}";
  "{""const"":{""name"":58,""us"":[]},""ie"":230}";
  "{""app"":{""arg"":2,""fn"":230},""ie"":231}";
  "{""app"":{""arg"":1,""fn"":231},""ie"":232}";
  "{""const"":{""name"":74,""us"":[0]},""ie"":233}";
  "{""app"":{""arg"":88,""fn"":233},""ie"":234}";
  "{""ie"":235,""natVal"":""7""}";
  "{""app"":{""arg"":235,""fn"":234},""ie"":236}";
  "{""const"":{""name"":76,""us"":[]},""ie"":237}";
  "{""app"":{""arg"":235,""fn"":237},""ie"":238}";
  "{""app"":{""arg"":238,""fn"":236},""ie"":239}";
  "{""app"":{""arg"":239,""fn"":120},""ie"":240}";
  "{""app"":{""arg"":239,""fn"":240},""ie"":241}";
  "{""forallE"":{""binderInfo"":""default"",""body"":241,""name"":84,""type"":232},""ie"":242}";
  "{""forallE"":{""binderInfo"":""default"",""body"":242,""name"":83,""type"":142},""ie"":243}";
  "{""forallE"":{""binderInfo"":""default"",""body"":243,""name"":82,""type"":142},""ie"":244}";
  "{""const"":{""name"":49,""us"":[4]},""ie"":245}";
  "{""app"":{""arg"":88,""fn"":245},""ie"":246}";
  "{""app"":{""arg"":239,""fn"":246},""ie"":247}";
  "{""ie"":248,""lam"":{""binderInfo"":""default"",""body"":247,""name"":84,""type"":232}}";
  "{""ie"":249,""lam"":{""binderInfo"":""default"",""body"":248,""name"":83,""type"":142}}";
  "{""ie"":250,""lam"":{""binderInfo"":""default"",""body"":249,""name"":82,""type"":142}}";
  "{""thm"":{""all"":[78],""levelParams"":[],""name"":78,""type"":244,""value"":250}}";
  "{""const"":{""name"":15,""us"":[0]},""ie"":251}";
  "{""app"":{""arg"":142,""fn"":251},""ie"":252}";
  "{""app"":{""arg"":230,""fn"":252},""ie"":253}";
  "{""forallE"":{""binderInfo"":""default"",""body"":88,""name"":25,""type"":253},""ie"":254}";
  "{""const"":{""name"":18,""us"":[0,4]},""ie"":255}";
  "{""app"":{""arg"":142,""fn"":255},""ie"":256}";
  "{""app"":{""arg"":230,""fn"":256},""ie"":257}";
  "{""app"":{""arg"":88,""fn"":257},""ie"":258}";
  "{""in"":85,""num"":{""i"":10,""pre"":81}}";
  "{""ie"":259,""lam"":{""binderInfo"":""default"",""body"":239,""name"":85,""type"":142}}";
  "{""app"":{""arg"":259,""fn"":258},""ie"":260}";
  "{""const"":{""name"":78,""us"":[]},""ie"":261}";
  "{""app"":{""arg"":261,""fn"":260},""ie"":262}";
  "{""app"":{""arg"":1,""fn"":262},""ie"":263}";
  "{""ie"":264,""lam"":{""binderInfo"":""default"",""body"":263,""name"":25,""type"":253}}";
  "{""def"":{""all"":[77],""hints"":{""regular"":2},""levelParams"":[],""name"":77,""safety"":""safe"",""type"":254,""value"":264}}";
  "{""in"":86,""str"":{""pre"":0,""str"":""liftPropProp""}}";
  "{""forallE"":{""binderInfo"":""default"",""body"":142,""name"":25,""type"":253},""ie"":265}";
  "{""const"":{""name"":18,""us"":[0,0]},""ie"":266}";
  "{""app"":{""arg"":142,""fn"":266},""ie"":267}";
  "{""app"":{""arg"":230,""fn"":267},""ie"":268}";
  "{""app"":{""arg"":142,""fn"":268},""ie"":269}";
  "{""in"":87,""num"":{""i"":3247878920,""pre"":38}}";
  "{""in"":88,""str"":{""pre"":87,""str"":""_hygCtx""}}";
  "{""in"":89,""str"":{""pre"":88,""str"":""_hyg""}}";
  "{""in"":90,""num"":{""i"":10,""pre"":89}}";
  "{""ie"":270,""lam"":{""binderInfo"":""default"",""body"":144,""name"":90,""type"":142}}";
  "{""app"":{""arg"":270,""fn"":269},""ie"":271}";
  "{""in"":91,""num"":{""i"":17,""pre"":89}}";
  "{""in"":92,""num"":{""i"":19,""pre"":89}}";
  "{""in"":93,""num"":{""i"":21,""pre"":89}}";
  "{""ie"":272,""lam"":{""binderInfo"":""default"",""body"":173,""name"":93,""type"":232}}";
  "{""ie"":273,""lam"":{""binderInfo"":""default"",""body"":272,""name"":92,""type"":142}}";
  "{""ie"":274,""lam"":{""binderInfo"":""default"",""body"":273,""name"":91,""type"":142}}";
  "{""app"":{""arg"":274,""fn"":271},""ie"":275}";
  "{""app"":{""arg"":1,""fn"":275},""ie"":276}";
  "{""ie"":277,""lam"":{""binderInfo"":""default"",""body"":276,""name"":25,""type"":253}}";
  "{""thm"":{""all"":[86],""levelParams"":[],""name"":86,""type"":265,""value"":277}}";
  "{""in"":94,""str"":{""pre"":0,""str"":""liftTypeTypeMk""}}";
  "{""const"":{""name"":35,""us"":[]},""ie"":278}";
  "{""const"":{""name"":17,""us"":[4]},""ie"":279}";
  "{""app"":{""arg"":88,""fn"":279},""ie"":280}";
  "{""app"":{""arg"":127,""fn"":280},""ie"":281}";
  "{""app"":{""arg"":1,""fn"":281},""ie"":282}";
  "{""app"":{""arg"":282,""fn"":278},""ie"":283}";
  "{""app"":{""arg"":283,""fn"":120},""ie"":284}";
  "{""app"":{""arg"":1,""fn"":284},""ie"":285}";
  "{""forallE"":{""binderInfo"":""default"",""body"":285,""name"":29,""type"":88},""ie"":286}";
  "{""app"":{""arg"":283,""fn"":246},""ie"":287}";
  "{""ie"":288,""lam"":{""binderInfo"":""default"",""body"":287,""name"":29,""type"":88}}";
  "{""thm"":{""all"":[94],""levelParams"":[],""name"":94,""type"":286,""value"":288}}";
  "{""in"":95,""str"":{""pre"":0,""str"":""liftPropTypeMk""}}";
  "{""const"":{""name"":77,""us"":[]},""ie"":289}";
  "{""const"":{""name"":17,""us"":[0]},""ie"":290}";
  "{""app"":{""arg"":142,""fn"":290},""ie"":291}";
  "{""app"":{""arg"":230,""fn"":291},""ie"":292}";
  "{""app"":{""arg"":144,""fn"":292},""ie"":293}";
  "{""app"":{""arg"":293,""fn"":289},""ie"":294}";
  "{""app"":{""arg"":294,""fn"":120},""ie"":295}";
  "{""app"":{""arg"":239,""fn"":295},""ie"":296}";
  "{""app"":{""arg"":294,""fn"":246},""ie"":297}";
  "{""thm"":{""all"":[95],""levelParams"":[],""name"":95,""type"":296,""value"":297}}";
  "{""in"":96,""str"":{""pre"":0,""str"":""indType""}}";
  "{""const"":{""name"":23,""us"":[4]},""ie"":298}";
  "{""app"":{""arg"":88,""fn"":298},""ie"":299}";
  "{""app"":{""arg"":127,""fn"":299},""ie"":300}";
  "{""in"":97,""num"":{""i"":743075342,""pre"":38}}";
  "{""in"":98,""str"":{""pre"":97,""str"":""_hygCtx""}}";
  "{""in"":99,""str"":{""pre"":98,""str"":""_hyg""}}";
  "{""in"":100,""num"":{""i"":8,""pre"":99}}";
  "{""ie"":301,""lam"":{""binderInfo"":""default"",""body"":142,""name"":100,""type"":128}}";
  "{""app"":{""arg"":301,""fn"":300},""ie"":302}";
  "{""app"":{""arg"":167,""fn"":302},""ie"":303}";
  "{""app"":{""arg"":1,""fn"":303},""ie"":304}";
  "{""ie"":305,""lam"":{""binderInfo"":""default"",""body"":304,""name"":25,""type"":128}}";
  "{""thm"":{""all"":[96],""levelParams"":[],""name"":96,""type"":162,""value"":305}}";
  "{""in"":101,""str"":{""pre"":0,""str"":""indProp""}}";
  "{""const"":{""name"":23,""us"":[0]},""ie"":306}";
  "{""app"":{""arg"":142,""fn"":306},""ie"":307}";
  "{""app"":{""arg"":230,""fn"":307},""ie"":308}";
  "{""in"":102,""num"":{""i"":4288494556,""pre"":38}}";
  "{""in"":103,""str"":{""pre"":102,""str"":""_hygCtx""}}";
  "{""in"":104,""str"":{""pre"":103,""str"":""_hyg""}}";
  "{""in"":105,""num"":{""i"":8,""pre"":104}}";
  "{""ie"":309,""lam"":{""binderInfo"":""default"",""body"":142,""name"":105,""type"":253}}";
  "{""app"":{""arg"":309,""fn"":308},""ie"":310}";
  "{""app"":{""arg"":270,""fn"":310},""ie"":311}";
  "{""app"":{""arg"":1,""fn"":311},""ie"":312}";
  "{""ie"":313,""lam"":{""binderInfo"":""default"",""body"":312,""name"":25,""type"":253}}";
  "{""thm"":{""all"":[101],""levelParams"":[],""name"":101,""type"":265,""value"":313}}";
  "{""in"":106,""str"":{""pre"":15,""str"":""sound""}}";
  "{""app"":{""arg"":2,""fn"":13},""ie"":314}";
  "{""app"":{""arg"":1,""fn"":314},""ie"":315}";
  "{""app"":{""arg"":63,""fn"":151},""ie"":316}";
  "{""app"":{""arg"":26,""fn"":73},""ie"":317}";
  "{""app"":{""arg"":25,""fn"":317},""ie"":318}";
  "{""app"":{""arg"":13,""fn"":318},""ie"":319}";
  "{""app"":{""arg"":319,""fn"":316},""ie"":320}";
  "{""app"":{""arg"":2,""fn"":318},""ie"":321}";
  "{""app"":{""arg"":321,""fn"":320},""ie"":322}";
  "{""forallE"":{""binderInfo"":""default"",""body"":322,""name"":8,""type"":315},""ie"":323}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":323,""name"":22,""type"":13},""ie"":324}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":324,""name"":4,""type"":2},""ie"":325}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":325,""name"":16,""type"":5},""ie"":326}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":326,""name"":3,""type"":17},""ie"":327}";
  "{""axiom"":{""isUnsafe"":false,""levelParams"":[11],""name"":106,""type"":327}}";
  "{""in"":107,""str"":{""pre"":0,""str"":""soundType""}}";
  "{""app"":{""arg"":128,""fn"":119},""ie"":328}";
  "{""app"":{""arg"":13,""fn"":281},""ie"":329}";
  "{""app"":{""arg"":329,""fn"":328},""ie"":330}";
  "{""app"":{""arg"":2,""fn"":281},""ie"":331}";
  "{""app"":{""arg"":331,""fn"":330},""ie"":332}";
  "{""forallE"":{""binderInfo"":""default"",""body"":332,""name"":44,""type"":170},""ie"":333}";
  "{""forallE"":{""binderInfo"":""default"",""body"":333,""name"":22,""type"":88},""ie"":334}";
  "{""forallE"":{""binderInfo"":""default"",""body"":334,""name"":4,""type"":88},""ie"":335}";
  "{""const"":{""name"":106,""us"":[4]},""ie"":336}";
  "{""app"":{""arg"":88,""fn"":336},""ie"":337}";
  "{""app"":{""arg"":127,""fn"":337},""ie"":338}";
  "{""app"":{""arg"":13,""fn"":338},""ie"":339}";
  "{""app"":{""arg"":2,""fn"":339},""ie"":340}";
  "{""app"":{""arg"":1,""fn"":340},""ie"":341}";
  "{""ie"":342,""lam"":{""binderInfo"":""default"",""body"":341,""name"":44,""type"":170}}";
  "{""ie"":343,""lam"":{""binderInfo"":""default"",""body"":342,""name"":22,""type"":88}}";
  "{""ie"":344,""lam"":{""binderInfo"":""default"",""body"":343,""name"":4,""type"":88}}";
  "{""thm"":{""all"":[107],""levelParams"":[],""name"":107,""type"":335,""value"":344}}";
  "{""in"":108,""str"":{""pre"":0,""str"":""soundProp""}}";
  "{""const"":{""name"":1,""us"":[0]},""ie"":345}";
  "{""app"":{""arg"":253,""fn"":345},""ie"":346}";
  "{""app"":{""arg"":13,""fn"":292},""ie"":347}";
  "{""app"":{""arg"":347,""fn"":346},""ie"":348}";
  "{""app"":{""arg"":2,""fn"":292},""ie"":349}";
  "{""app"":{""arg"":349,""fn"":348},""ie"":350}";
  "{""forallE"":{""binderInfo"":""default"",""body"":350,""name"":44,""type"":232},""ie"":351}";
  "{""forallE"":{""binderInfo"":""default"",""body"":351,""name"":22,""type"":142},""ie"":352}";
  "{""forallE"":{""binderInfo"":""default"",""body"":352,""name"":4,""type"":142},""ie"":353}";
  "{""const"":{""name"":106,""us"":[0]},""ie"":354}";
  "{""app"":{""arg"":142,""fn"":354},""ie"":355}";
  "{""app"":{""arg"":230,""fn"":355},""ie"":356}";
  "{""app"":{""arg"":13,""fn"":356},""ie"":357}";
  "{""app"":{""arg"":2,""fn"":357},""ie"":358}";
  "{""app"":{""arg"":1,""fn"":358},""ie"":359}";
  "{""ie"":360,""lam"":{""binderInfo"":""default"",""body"":359,""name"":44,""type"":232}}";
  "{""ie"":361,""lam"":{""binderInfo"":""default"",""body"":360,""name"":22,""type"":142}}";
  "{""ie"":362,""lam"":{""binderInfo"":""default"",""body"":361,""name"":4,""type"":142}}";
  "{""thm"":{""all"":[108],""levelParams"":[],""name"":108,""type"":353,""value"":362}}"
].

Definition features : list string := [
  "{""meta"": {""exporter"": {""name"": ""hand-written"", ""version"": ""1""}, ""format"": {""version"": ""3.1.0""}}}";
  "{""in"": 1, ""str"": {""pre"": 0, ""str"": ""Caf\u00e9""}}";
  "{""in"":2,""str"":{""pre"":1,""str"":""x""}}";
  "{""in"":5,""num"":{""i"":3,""pre"":2}}";
  "{""str"":{""str"":""u"",""pre"":0},""in"":7}";
  "{""in"":8,""str"":{""pre"":0,""str"":""v""}}";
  "{""in"":9,""str"":{""pre"":0,""str"":""T""}}";
  "{""in"":10,""str"":{""pre"":9,""str"":""mk""}}";
  "{""in"":11,""str"":{""pre"":9,""str"":""rec""}}";
  "{""in"":12,""str"":{""pre"":0,""str"":""Quot""}}";
  "{""in"":13,""str"":{""pre"":12,""str"":""mk""}}";
  "{""in"":14,""str"":{""pre"":12,""str"":""lift""}}";
  "{""in"":15,""str"":{""pre"":12,""str"":""ind""}}";
  "{""in"":16,""str"":{""pre"":0,""str"":""a""}}";
  "";
  "{""il"":1,""param"":7}";
  "{""il"":2,""param"":8}";
  "{""il"":3,""succ"":1}";
  "{""il"":4,""max"":[3,2]}";
  "{""imax"": [0, 4], ""il"": 5}";
  "{""ie"":0,""sort"":0}";
  "{""ie"":1,""sort"":5}";
  "{""bvar"":0,""ie"":2}";
  "{""const"":{""name"":5,""us"":[1,4]},""ie"":3}";
  "{""app"":{""arg"":2,""fn"":3},""ie"":4}";
  "{""forallE"":{""binderInfo"":""default"",""body"":0,""name"":16,""type"":0},""ie"":5}";
  "{""forallE"":{""binderInfo"":""implicit"",""body"":2,""name"":16,""type"":1},""ie"":6}";
  "{""ie"":7,""lam"":{""binderInfo"":""strictImplicit"",""body"":2,""name"":0,""type"":0}}";
  "{""ie"": 8, ""lam"": {""type"": 1, ""name"": 16, ""body"": 4, ""binderInfo"": ""instImplicit"", ""extra"": ""ignored""}}";
  "{""ie"":9,""letE"":{""body"":2,""name"":16,""nondep"":true,""type"":0,""value"":0}}";
  "{""ie"":10,""natVal"":""12345678901234567890""}";
  "{""ie"":11,""natVal"":42}";
  "{""ie"":12,""strVal"":""h\u00e9llo \""q\""\n\ttab""}";
  "{""ie"":13,""proj"":{""idx"":0,""struct"":4,""typeName"":9}}";
  "{""ie"":14,""mdata"":{""data"":{""k"":""v"",""b"":[1,{""x"":null}],""t"":true},""expr"":4}}";
  "{""ie"":40,""sort"":3}";
  "{""axiom"":{""isUnsafe"":false,""levelParams"":[7],""name"":2,""type"":1}}";
  "{""axiom"":{""isUnsafe"":true,""levelParams"":[],""name"":5,""type"":0}}";
  "{""def"":{""all"":[16],""hints"":""abbrev"",""levelParams"":[],""name"":16,""safety"":""safe"",""type"":0,""value"":7}}";
  "{""def"":{""all"":[16],""hints"":""opaque"",""levelParams"":[7],""name"":16,""safety"":""unsafe"",""type"":0,""value"":8}}";
  "{""def"": {""all"": [16], ""hints"": {""regular"": 3}, ""levelParams"": [7, 8], ""name"": 16, ""safety"": ""partial"", ""type"": 0, ""value"": 9}}";
  "{""thm"":{""all"":[2],""levelParams"":[],""name"":2,""type"":0,""value"":13}}";
  "{""opaque"":{""all"":[2],""isUnsafe"":true,""levelParams"":[],""name"":2,""type"":0,""value"":14}}";
  "{""opaque"":{""all"":[2],""levelParams"":[],""name"":2,""type"":0,""value"":10}}";
  "{""quot"":{""kind"":""type"",""levelParams"":[7],""name"":12,""type"":6}}";
  "{""quot"":{""kind"":""ctor"",""levelParams"":[7],""name"":13,""type"":6}}";
  "{""quot"":{""kind"":""lift"",""levelParams"":[7,8],""name"":14,""type"":6}}";
  "{""quot"":{""kind"":""ind"",""levelParams"":[7],""name"":15,""type"":6}}";
  "{""inductive"":{""ctors"":[{""cidx"":0,""induct"":9,""isUnsafe"":false,""levelParams"":[7],""name"":10,""numFields"":1,""numParams"":0,""type"":6}],""recs"":[{""all"":[9],""isUnsafe"":false,""k"":false,""levelParams"":[8,7],""name"":11,""numIndices"":0,""numMinors"":1,""numMotives"":1,""numParams"":0,""rules"":[{""ctor"":10,""nfields"":1,""rhs"":7}],""type"":5}],""types"":[{""all"":[9],""ctors"":[10],""isRec"":false,""isReflexive"":false,""isUnsafe"":false,""levelParams"":[7],""name"":9,""numIndices"":0,""numNested"":0,""numParams"":0,""type"":1}]}}"
].

Example direct_import_reprint : reprint_identical (unlines direct_import) = true.
Proof. vm_compute. reflexivity. Qed.

Example quot_import_reprint : reprint_identical (unlines quot_import) = true.
Proof. vm_compute. reflexivity. Qed.

Example features_reprint : reprint_fixpoint (unlines features) = true.
Proof. vm_compute. reflexivity. Qed.

Example features_lines : option_map (fun f => List.length (lf_lines f)) (parse_lean (unlines features)) = Some 47.
Proof. vm_compute. reflexivity. Qed.
