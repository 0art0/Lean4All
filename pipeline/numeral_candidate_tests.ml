(* Distributed under the terms of the MIT license. *)
(* These are candidate/reference tests, including intentionally malformed
   metadata. Candidates are hints: public typing/forgery tests separately
   exercise their unchanged independent validation. *)
open Ast
open Kernames
let checks = ref 0
let require label ok =
  incr checks; if not ok then failwith ("numeral candidate: " ^ label)
let key label = MPfile [Byte_string.of_string "CandidateTests"], Byte_string.of_string label
let ind i = { inductive_mind = key ("Nat" ^ string_of_int i); inductive_ind = Datatypes.O }
let numeral i n = Rocq_tNat (ind i, Z.of_int n)
let constant ?(relevance=BasicAst.Relevant) body = Env.ConstantDecl {
  Env.cst_type = Rocq_tInd (ind 0, []); Env.cst_body = body;
  Env.cst_universes = Universes.Monomorphic_ctx; Env.cst_relevance = relevance;
  Env.cst_quot = None; Env.cst_height = Datatypes.O; Env.cst_abbrev = false; Env.cst_opaque = false }
let reference = TemplateNatArithmeticEvaluator.arithmetic_size_candidate_reference
let same a b = match a, b with
  | None, None -> true
  | Some (i,n), Some (j,m) -> eq_inductive_def i j && Z.equal n m
  | _ -> false
let check label declarations raw =
  let expected = reference declarations raw in
  let got = TemplateNatArithmeticEvaluator.arithmetic_size_candidate declarations raw in
  require label (same expected got);
  require (label ^ " / repeated") (same expected
    (TemplateNatArithmeticEvaluator.arithmetic_size_candidate declarations raw))
let observe declarations raw calls =
  Numeral_candidate_cache.share declarations raw (fun () -> incr calls; reference declarations raw)
let k = key "value"
let raw = Rocq_tConst (k, [])
let () =
  check "empty prefix" [] raw;
  check "extended prefix" [k,constant(Some(numeral 0 4))] raw;
  check "restored empty prefix" [] raw;
  let left_key=MPfile [Byte_string.of_string "Left"],Byte_string.of_string "same" in
  let right_key=MPfile [Byte_string.of_string "Right"],Byte_string.of_string "same" in
  let ds=[left_key,constant(Some(numeral 0 1));right_key,constant(Some(numeral 0 2))] in
  for _=1 to 10 do
    check "module-qualified left key" ds (Rocq_tConst(left_key,[]));
    check "module-qualified right key" ds (Rocq_tConst(right_key,[]))
  done;
  let a=key "alias" and b=key "older" in
  let aliases = [a,constant (Some (Rocq_tConst (b, []))); b,constant (Some (numeral 0 23))] in
  require "ordered alias value" (same (reference aliases (Rocq_tConst(a,[]))) (Some(ind 0,Z.of_int 23)));
  check "ordered alias" aliases (Rocq_tConst(a,[]));
  let cycle=[a,constant(Some(Rocq_tConst(b,[]))); b,constant(Some(Rocq_tConst(a,[])))] in
  check "finite malformed alias cycle" cycle (Rocq_tConst(a,[]));
  check "missing name" aliases raw;
  check "temporary signature" [k,constant None] raw;
  check "irrelevant shadows older relevant" [k,constant ~relevance:BasicAst.Irrelevant (Some(numeral 0 1));k,constant(Some(numeral 0 2))] raw;
  let head=a,constant(Some raw) in
  let left=head::[k,constant(Some(numeral 0 1))] in
  let right=head::[k,constant(Some(numeral 0 2))] in
  for _=1 to 20 do
    check "shared head, distinct older definitions / left" left (Rocq_tConst(a,[]));
    check "shared head, distinct older definitions / right" right (Rocq_tConst(a,[]))
  done;
  (* All inputs stay live across capacity resets; semantic equality never
     conflates two physically different declaration prefixes. *)
  let scopes=Array.init 40(fun i->[k,constant(Some(numeral (i mod 3) i))]) in
  for pass=0 to 2 do
    Array.iteri(fun i ds->check "live sibling scopes" ds raw;
      require "actual sibling result" (same(reference ds raw)(Some(ind(i mod 3),Z.of_int i))))scopes;
    if pass=1 then Gc.full_major()
  done;
  let scope=[k,constant(Some(numeral 0 42))] in
  let calls=ref 0 in
  ignore(observe scope raw calls);ignore(observe scope raw calls);Gc.full_major();
  ignore(observe scope raw calls);
  require "same scope computes once across GC" (!calls=1);
  let equal_name = MPfile [Byte_string.Cons('C',Byte_string.of_string "andidateTests")], Byte_string.Cons('v',Byte_string.of_string "alue") in
  ignore(observe scope (Rocq_tConst(equal_name,[])) calls);
  require "same logical name, different bytestring representation" (!calls=1);
  let distinct_scope=Stdlib.List.map(fun(name,decl)->name,decl)scope in
  ignore(observe distinct_scope raw calls);
  require "different physical prefix recomputes" (!calls=2);
  let before= !calls in
  ignore(observe scope (numeral 0 1) calls);ignore(observe scope (numeral 0 1) calls);
  require "nonconstant terms not cached" (!calls=before+2);
  let byte_key=MPfile [Byte_string.of_string "LeanDirectStringChars"],Byte_string.of_string "65" in
  let byte_scope=[byte_key,constant(Some(Rocq_tApp(Rocq_tVar(Byte_string.of_string "Char"),[numeral 0 65;Rocq_tVar(Byte_string.of_string "proof")])))] in
  check "generated character candidate" byte_scope (Rocq_tConst(byte_key,[]));
  let projected=Rocq_tProj({proj_ind=ind 0;proj_npars=Datatypes.O;proj_arg=Datatypes.O},Rocq_tConst(byte_key,[])) in
  let calls=ref 0 in
  ignore(observe byte_scope projected calls);ignore(observe byte_scope projected calls);
  require "projection candidates are computed, not conflated with constants" (!calls=2);
  check "projected byte reference" byte_scope projected;
  let rec nat n=if n=0 then Datatypes.O else Datatypes.S(nat(n-1)) in
  let instance i=[Universes.Universe.make(Universes.LevelExpr.make(Universes.Level.Rocq_lvar(nat i)))] in
  let scope=[k,constant(Some(numeral 0 73))] in
  let calls=ref 0 in
  for i=0 to 2048 do
    let query=Rocq_tConst(k,instance i) in
    require "universe-specific reference" (same(observe scope query calls)(reference scope query))
  done;
  require "distinct universe instances compute separately" (!calls=2049);
  ignore(observe scope (Rocq_tConst(k,instance 0)) calls);
  require "capacity drops old instances, including same-name lists" (!calls=2050);
  ignore(observe scope (Rocq_tConst(k,instance 0)) calls);
  require "equal fresh instance uses cached result" (!calls=2050);
  let scope=[k,constant(Some(numeral 0 81))] in
  let calls=ref 0 in
  ignore(observe scope raw calls);
  let more=Array.init 9(fun i->[k,constant(Some(numeral 1 i))]) in
  Array.iter(fun ds->let n=ref 0 in ignore(observe ds raw n))more;
  ignore(observe scope raw calls);
  require "global bound evicts even live prefixes" (!calls=2);
  let weak=Weak.create 1 in
  let populate () =
    let ds=[key "ephemeral",constant(Some(numeral 0 2))] in
    Weak.set weak 0(Some ds);
    ignore(Numeral_candidate_cache.share ds (Rocq_tConst(key "ephemeral",[]))
      (fun()->reference ds (Rocq_tConst(key "ephemeral",[])))) in
  populate();Gc.full_major();Gc.full_major();
  require "cache does not retain unreachable prefix" (Weak.get weak 0=None);
  for i=0 to 1499 do
    let value=key("generated" ^ string_of_int i) and alias=key("alias" ^ string_of_int i) in
    let ds=[alias,constant(Some(Rocq_tConst(value,[])));value,constant(Some(numeral (i mod 7) i))] in
    check "generated alias" ds (Rocq_tConst(alias,[]));
    check "generated value" ds (Rocq_tConst(value,[]));
    check "generated shadow" ((value,constant None)::ds) (Rocq_tConst(value,[]));
    check "generated absent" ds raw;
    if i mod 100=0 then Gc.full_major()
  done;
  Printf.printf "PASS numeral candidates (%d reference, scope, universe, eviction and GC checks)\n%!" !checks
