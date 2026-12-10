(* Distributed under the terms of the MIT license. *)
open Datatypes
open Ast

let checks=ref 0
let require message condition = incr checks; if not condition then failwith message
let rec nat n=if n=0 then O else S(nat(n-1))
let na={BasicAst.binder_name=BasicAst.Rocq_nAnon;binder_relevance=BasicAst.Relevant}
let named={na with BasicAst.binder_name=BasicAst.Rocq_nNamed(Byte_string.of_string "x")}
let irrelevant={na with BasicAst.binder_relevance=BasicAst.Irrelevant}
let sort=cached_Rocq_tSort Universes.Sort.type1
let rel n=cached_Rocq_tRel(nat n)
let key=(Kernames.MPfile [],Byte_string.of_string "ExactSharingTests")
let ind={Kernames.inductive_mind=key;inductive_ind=O}
let ci={BasicAst.ci_ind=ind;ci_npar=O;ci_relevance=BasicAst.Relevant}
let projection={Kernames.proj_ind=ind;proj_npars=O;proj_arg=O}
let pred ()={puinst=[];pparams=[rel 1];pcontext=[na];preturn=rel 2;pinvert=None}
let branch ()={bcontext=[na];bbody=rel 0}
let def ()={TemplateBasicAst.dname=na;dtype=sort;dbody=rel 0;rarg=O}
let univ=match Universes.Sort.type1 with Universes.Sort.Rocq_sType u->u|_->assert false
let same a b=a==b || TemplateSyntaxEquality.eqb_template_term a b
let distinct a b=require "different payloads never merge"(a!=b)
let integer=Uint63.of_int 17
let float=Float64.of_float 1.25
let string=Pstring.unsafe_of_string "\000\255"
let atoms ()=[rel 0;rel 1;rel 7;sort;cached_Rocq_tVar(Byte_string.of_string "v");
 cached_Rocq_tConst key [];cached_Rocq_tInd ind [];cached_Rocq_tConstruct ind O [];
 cached_Rocq_tInt integer;cached_Rocq_tFloat float;cached_Rocq_tString string;
 cached_Rocq_tNat ind (Z.shift_left Z.one 4096)]

let all_shapes ()=atoms()@[
 cached_Rocq_tEvar O [rel 1];cached_Rocq_tCast (rel 0) BasicAst.Cast sort;
 cached_Rocq_tProd na sort (rel 0);cached_Rocq_tLambda na sort (rel 0);
 cached_Rocq_tLetIn na (rel 0) sort (rel 1);
 cached_Rocq_tApp (rel 0) [rel 1;rel 1];
 cached_Rocq_tCase ci (pred()) (rel 1) [branch()];
 cached_Rocq_tProj projection (rel 1);
 cached_Rocq_tFix [def()] O;cached_Rocq_tCoFix [def()] O;
 cached_Rocq_tArray univ [rel 0;rel 1] (rel 2) sort]

let metadata_controls ()=
 let a=all_shapes() and b=all_shapes() in
 Stdlib.List.iter2(fun x y->require "exact constructor sharing"(x==y))a b;
 distinct (cached_Rocq_tLambda na sort (rel 0)) (cached_Rocq_tLambda named sort (rel 0));
 distinct (cached_Rocq_tLambda na sort (rel 0)) (cached_Rocq_tLambda irrelevant sort (rel 0));
 let p=pred() in let make ci p c bs=cached_Rocq_tCase ci p c bs in
 let original=make ci p (rel 1) [branch()] in
 Stdlib.List.iter(distinct original)[
  make {ci with BasicAst.ci_npar=S O} p (rel 1) [branch()];
  make {ci with BasicAst.ci_relevance=BasicAst.Irrelevant} p (rel 1) [branch()];
  make ci {p with pparams=[rel 2]} (rel 1) [branch()];
  make ci {p with pcontext=[named]} (rel 1) [branch()];
  make ci {p with preturn=rel 3} (rel 1) [branch()];
  make ci {p with pinvert=Some []} (rel 1) [branch()];
  make ci p (rel 2) [branch()];
  make ci p (rel 1) [{bcontext=[named];bbody=rel 0}];
  make ci p (rel 1) [{bcontext=[na];bbody=rel 1}]];
 (* None and Some [] intentionally collide in the existing case hash. *)
 let inverted=make ci {p with pinvert=Some []} (rel 1) [branch()] in
 require "real hash collision exercised"(cached_hash original=cached_hash inverted);
 distinct original inverted;
 require "recover canonical node after a colliding lookup"
   (make ci p (rel 1) [branch()] == original);
 require "recover both nodes sharing the same hash"
   (make ci {p with pinvert=Some []} (rel 1) [branch()] == inverted);
 let d=def() in let original=cached_Rocq_tFix [d] O in
 Stdlib.List.iter(distinct original)[cached_Rocq_tCoFix [d] O;
  cached_Rocq_tFix [{d with TemplateBasicAst.dname=named}] O;
  cached_Rocq_tFix [{d with TemplateBasicAst.dtype=rel 0}] O;
  cached_Rocq_tFix [{d with TemplateBasicAst.dbody=rel 1}] O;
  cached_Rocq_tFix [{d with TemplateBasicAst.rarg=S O}] O;
  cached_Rocq_tFix [d] (S O)];
 let a=Rocq_tProd(0,0,na,sort,rel 0) and b=Rocq_tProd(0,0,na,sort,rel 1) in
 distinct (cached_intern_exact a) (cached_intern_exact b);
 let plus=cached_Rocq_tFloat(Float64.of_float 0.) in
 let minus=cached_Rocq_tFloat(Float64.of_float(-0.)) in
 distinct plus minus;
 let nan bits=cached_Rocq_tFloat(Float64.of_float(Int64.float_of_bits bits)) in
 distinct (nan 0x7ff8000000000001L) (nan 0x7ff8000000000002L)

let differential ()=
 Random.init 77821;
 let pool=ref(all_shapes()) in
 let pick()=Stdlib.List.nth !pool (Random.int(Stdlib.min 64(Stdlib.List.length !pool))) in
 let fresh()=match Random.int 10 with
 |0->cached_Rocq_tLambda na (pick()) (pick())
 |1->cached_Rocq_tProd na (pick()) (pick())
 |2->cached_Rocq_tLetIn na (pick()) (pick()) (pick())
 |3->let t=pick() in cached_Rocq_tApp (pick()) [t;t]
 |4->cached_Rocq_tEvar O [pick();pick()]
 |5->cached_Rocq_tCase ci {(pred()) with pparams=[pick()];preturn=pick();pinvert=Some[pick()]} (pick()) [{bcontext=[na;named];bbody=pick()}]
 |6->cached_Rocq_tFix [{(def()) with TemplateBasicAst.dtype=pick();dbody=pick()};def()] O
 |7->cached_Rocq_tCoFix [{(def()) with TemplateBasicAst.dbody=pick()}] O
 |8->cached_Rocq_tArray univ [pick();pick()] (pick()) (pick())
 |_->cached_Rocq_tProj projection (pick()) in
 for i=0 to 2047 do
  let t=fresh() in
  for j=0 to 2 do
   let n=nat((i+j)mod 5) and k=nat((i*3+j)mod 8) in
   let arguments=[pick();pick();pick()] in
   require "lift agrees with untouched extraction"(same (Ast.lift n k t) (Reference_transforms.lift n k t));
   require "substitution agrees with untouched extraction"(same (Ast.subst arguments k t) (Reference_transforms.subst arguments k t));
   require "closedness agrees with untouched extraction"(Ast.closedn k t=Reference_transforms.closedn k t)
  done;
  (* Keep reference tree expansion bounded while retaining shared subtrees. *)
  if Stdlib.List.length !pool<64 then pool:= !pool@[t]
 done

let dag_controls ()=
 let f=cached_Rocq_tConst key [] in
 let make leaf=let t=ref leaf in for _=1 to 30 do t:=cached_Rocq_tApp f [!t;!t] done;!t in
 let input=make(rel 0) in
 require "DAG closedness does not expand a billion occurrences"(Ast.closedn O (make sort));
 require "DAG lift does not expand a billion occurrences"(Ast.lift (S O) O input==make(rel 1));
 require "DAG substitution does not expand a billion occurrences"(Ast.subst [sort] O input==make sort);
 require "independent lifting parameter"(Ast.lift (nat 3) O input==make(rel 3));
 require "independent substitution parameter"(Ast.subst [rel 2] O input==make(rel 2));
 let shared=cached_Rocq_tApp f [rel 0;rel 1] in
 let t=cached_Rocq_tApp f [shared;cached_Rocq_tLambda na sort shared] in
 require "shared node at different binder depths"(same(Ast.lift (S O) O t)(Reference_transforms.lift (S O) O t));
 require "substitution at different binder depths"(same(Ast.subst [sort] O t)(Reference_transforms.subst [sort] O t))

let weak_controls ()=
 let create ()=
  let argument=cached_Rocq_tVar(Byte_string.of_string "only-weak-argument") in
  let input=cached_Rocq_tApp (rel 0) [rel 0] in
  let result=Ast.subst [argument] O input in
  let weak=Weak.create 1 in Weak.set weak 0(Some result);weak in
 let weak=create() in Gc.full_major();Gc.full_major();
 require "constructor table and transform scopes retain no dead result"(not(Weak.check weak 0));
 let _,before,limit=cached_intern_stats() in
 for i=0 to limit+1 do ignore(cached_Rocq_tNat ind (Z.of_int(i+2000000))) done;
 let writes,after,capacity=cached_intern_stats() in
 require "weak table storage is bounded"(after>before && writes<=capacity)

let ()=
 metadata_controls();differential();dag_controls();weak_controls();
 Printf.printf "PASS exact syntax sharing (%d payload, collision, differential, DAG, weak-GC and capacity checks)\n%!" !checks
