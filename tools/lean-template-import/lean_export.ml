(* The 3.1 NDJSON format, kept as a DAG. Names retain their components: Lean
   identifiers containing punctuation must not collide after sanitisation. *)
type component = Str of string | Num of int
type name = component list
type level = Zero | Succ of int | Max of int * int | IMax of int * int | Param of name
type expr =
  | Bound of int | Sort of int | Const of name * int list | App of int * int
  | Lam of name * int * int | Pi of name * int * int
  | Let of name * int * int * int | Proj of name * int * int
  | Nat of string | String of string
type constant = { name : name; univs : name list; ty : int; body : int option;
                  theorem : bool }
type constructor = { cname : name; cty : int; nfields : int }
type rule = { ctor : name; nfields : int; rhs : int }
type recursor = { rname : name; runivs : name list; rty : int; rules : rule list;
                  nparams : int; nindices : int; nmotives : int; nminors : int }
type inductive = { iname : name; iunivs : name list; ity : int; nparams : int;
                   nindices : int; recursive : bool; ctors : constructor list;
                   recs : recursor list }
type quotient_kind = QuotType | QuotCtor | QuotLift | QuotInd
type quotient = { qkind : quotient_kind; qname : name; qunivs : name list; qty : int }
type declaration = Constant of constant | Inductive of inductive | Quotient of quotient
type t = { names : (int, name) Hashtbl.t; levels : (int, level) Hashtbl.t;
           exprs : (int, expr) Hashtbl.t; declarations : declaration list }
exception Error of string
exception Rejected of string
let error fmt = Printf.ksprintf (fun s -> raise (Error s)) fmt
let reject fmt = Printf.ksprintf (fun s -> raise (Rejected s)) fmt
let show n = String.concat "." (List.map(function Str s->s | Num n->string_of_int n)n)
let name_json n = `List(List.map(function Str s->`String s | Num n->`Int n)n)
let field k = function `Assoc xs -> (match List.assoc_opt k xs with
  | Some v -> v | None -> error "missing field %s" k) | _ -> error "expected object"
let int = function `Int n when n >= 0 -> n | _ -> error "expected nonnegative integer"
let str = function `String s -> s | _ -> error "expected string"
let bool = function `Bool b -> b | _ -> error "expected boolean"
let list = function `List xs -> xs | _ -> error "expected array"
let at table kind i = match Hashtbl.find_opt table i with
  | Some x -> x | None -> error "unknown %s id %d" kind i
let read path =
  let names = Hashtbl.create 127 and levels = Hashtbl.create 127
  and exprs = Hashtbl.create 1024 in
  Hashtbl.add names 0 []; Hashtbl.add levels 0 Zero;
  let declarations = ref [] and seen_meta = ref false in
  let nm j = at names "name" (int j) in
  let ns j = let ns=List.map nm (list (field "levelParams" j)) in
    if List.length(List.sort_uniq compare ns)<>List.length ns then reject "duplicate universe parameters";
    ns in
  let ex j = let i = int j in ignore (at exprs "expression" i); i in
  let lv j = let i = int j in ignore (at levels "level" i); i in
  let add table kind i v =
    if Hashtbl.mem table i then error "duplicate %s id %d" kind i;
    Hashtbl.add table i v in
  let tag keys j = match List.filter_map (fun k ->
    match j with `Assoc xs -> Option.map (fun v -> k,v) (List.assoc_opt k xs)
    | _ -> None) keys with [x] -> x | _ -> error "expected one record tag" in
  let decl_names = Hashtbl.create 127 in
  let reserve n = if Hashtbl.mem decl_names n then reject "duplicate declaration %s" (show n);
    Hashtbl.add decl_names n () in
  let safe p = match p with `Assoc fs ->
    (match List.assoc_opt "isUnsafe" fs,List.assoc_opt "safety" fs with
     | Some(`Bool true),_ | _,Some(`String("unsafe"|"partial")) ->
       reject "unsafe and partial declarations are not kernel proofs"
     | _->()) | _->() in
  let parse j =
    let has k = match j with `Assoc xs -> List.mem_assoc k xs | _ -> false in
    if has "meta" then begin
      if !seen_meta then error "duplicate metadata";
      let version = str (field "version" (field "format" (field "meta" j))) in
      if version <> "3.1.0" then error "unsupported export format %s" version;
      seen_meta := true
    end else begin
      if not !seen_meta then error "expected export metadata";
      if has "in" then begin
        let n = match tag ["str";"num"] j with
          | "str",p -> nm (field "pre" p) @ [Str(str (field "str" p))]
          | _,p -> nm (field "pre" p) @ [Num(int (field "i" p))] in
        add names "name" (int (field "in" j)) n
      end else if has "il" then begin
        let l = match tag ["succ";"max";"imax";"param"] j with
          | "succ",p -> Succ (lv p)
          | "param",p -> Param (nm p)
          | k,`List [a;b] -> if k="max" then Max(lv a,lv b) else IMax(lv a,lv b)
          | _ -> error "bad universe record" in
        add levels "level" (int (field "il" j)) l
      end else if has "ie" then begin
        let abstraction p = nm (field "name" p), ex (field "type" p), ex (field "body" p) in
        let e = match tag ["bvar";"sort";"const";"app";"lam";"forallE";
                                 "letE";"proj";"natVal";"strVal";"mdata"] j with
          | "bvar",p -> Bound (int p) | "sort",p -> Sort (lv p)
          | "const",p -> Const (nm (field "name" p), List.map lv (list (field "us" p)))
          | "app",p -> App (ex (field "fn" p),ex (field "arg" p))
          | "lam",p -> let n,a,b=abstraction p in Lam(n,a,b)
          | "forallE",p -> let n,a,b=abstraction p in Pi(n,a,b)
          | "letE",p -> Let(nm(field "name" p),ex(field "type" p),
                                ex(field "value" p),ex(field "body" p))
          | "proj",p -> Proj(nm(field "typeName" p),int(field "idx" p),ex(field "struct" p))
          | "natVal",(`Int n) when n >= 0 -> Nat (string_of_int n)
          | "natVal",(`String s) -> Nat s
          | "strVal",p -> String(str p)
          | "mdata",p -> at exprs "expression" (ex(field "expr" p))
          | _ -> error "bad expression record" in
        add exprs "expression" (int (field "ie" j)) e
      end else match tag ["axiom";"def";"thm";"opaque";"inductive";"quot"] j with
      | "quot",p ->
        let kind=str(field "kind" p) in
        let qkind,suffix,arity=match kind with
          | "type"->QuotType,[],1 | "ctor"->QuotCtor,[Str "mk"],1
          | "lift"->QuotLift,[Str "lift"],2 | "ind"->QuotInd,[Str "ind"],1
          | _->reject "unknown quotient primitive %s" kind in
        let qname=nm(field "name" p) and qunivs=ns p in
        if qname<>Str "Quot"::suffix then reject "misnamed quotient primitive";
        if List.length qunivs<>arity then reject "quotient universe arity mismatch";
        reserve qname;
        declarations:=Quotient{qkind;qname;qunivs;qty=ex(field "type" p)}::!declarations
      | "inductive",p ->
        let i = match list(field "types" p) with [i] -> i
          | _ -> error "mutual inductives are not implemented by the direct importer" in
        safe i;
        if int(field "numNested" i)<>0 then error "nested inductives are not implemented by the direct importer";
        let iname=nm(field "name" i) in reserve iname;
        let ctors=List.mapi (fun idx c -> safe c;
          if int(field "cidx" c)<>idx || nm(field "induct" c)<>iname ||
             int(field "numParams" c)<>int(field "numParams" i) then reject "inconsistent constructor metadata";
          let cname=nm(field "name" c) in reserve cname;
          {cname;cty=ex(field "type" c);nfields=int(field "numFields" c)}) (list(field "ctors" p)) in
        (* This importer handles the ordinary recursor, whose name is reserved
           even when its record is omitted by an export. *)
        let recname=iname@[Str "rec"] in
        let recs=List.map (fun r -> safe r;
          let rname=nm(field "name" r) in
          if rname<>recname then reject "misnamed recursor for %s" (show iname);
          reserve rname;
          {rname;runivs=ns r;rty=ex(field "type" r);
           nparams=int(field "numParams" r);nindices=int(field "numIndices" r);
           nmotives=int(field "numMotives" r);nminors=int(field "numMinors" r);
           rules=List.map(fun q -> {ctor=nm(field "ctor" q);nfields=int(field "nfields" q);
                                    rhs=ex(field "rhs" q)}) (list(field "rules" r))}) (list(field "recs" p)) in
        if recs=[] then reserve recname;
        declarations := Inductive {iname;iunivs=ns i;ity=ex(field "type" i);
          nparams=int(field "numParams" i);nindices=int(field "numIndices" i);
          recursive=bool(field "isRec" i);ctors;recs} :: !declarations
      | k,p ->
        safe p;
        let name=nm(field "name" p) in reserve name;
        declarations := Constant {name;univs=ns p;ty=ex(field "type" p);
          body=(if k="axiom" then None else Some(ex(field "value" p)));theorem=(k="thm")} :: !declarations
    end in
  let ch=open_in path in
  Fun.protect ~finally:(fun()->close_in ch) (fun()->
    let lineno=ref 0 in
    try while true do let l=input_line ch in incr lineno;
      if String.trim l<>"" then
        try parse (Yojson.Safe.from_string l) with
        | Error s -> error "%s:%d: %s" path !lineno s
        | Yojson.Json_error s -> error "%s:%d: %s" path !lineno s
    done with End_of_file -> ());
  if not !seen_meta then error "empty export";
  {names;levels;exprs;declarations=List.rev !declarations}
