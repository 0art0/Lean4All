(* Distributed under the terms of the MIT license. *)
open Ast
let checks=ref 0
let require message b = incr checks; if not b then failwith message
let rec nat n=if n=0 then Datatypes.O else Datatypes.S(nat(n-1))
let na={BasicAst.binder_name=BasicAst.Rocq_nAnon;binder_relevance=BasicAst.Relevant}
let sort=Rocq_tSort Universes.Sort.type1
let rel n=Rocq_tRel(nat n)
let key=(Kernames.MPfile [],Byte_string.of_string "SummaryTests")
let ind={Kernames.inductive_mind=key;inductive_ind=Datatypes.O}
let ci={BasicAst.ci_ind=ind;ci_npar=Datatypes.O;ci_relevance=BasicAst.Relevant}
let pred={puinst=[];pparams=[rel 1];pcontext=[na;na];preturn=rel 3;pinvert=Some[rel 2]}
let projection={Kernames.proj_ind=ind;proj_npars=Datatypes.O;proj_arg=Datatypes.O}
let def ty body={TemplateBasicAst.dname=na;dtype=ty;dbody=body;rarg=Datatypes.O}
let univ=match Universes.Sort.type1 with Universes.Sort.Rocq_sType u->u|_->assert false
let atoms=[rel 0;rel 1;rel 7;Rocq_tVar(Byte_string.of_string "open");sort;Rocq_tConst(key,[]);Rocq_tInd(ind,[]);Rocq_tConstruct(ind,Datatypes.O,[]);Rocq_tInt(Uint63.of_int 17);Rocq_tFloat(Float64.of_float(-0.));Rocq_tString(Pstring.unsafe_of_string "\000\255");Rocq_tNat(ind,Z.shift_left Z.one 4096)]
let shapes=[Rocq_tEvar(Datatypes.O,[rel 2]);Rocq_tCast(rel 0,BasicAst.Cast,sort);Rocq_tProd(na,rel 0,rel 1);Rocq_tLambda(na,sort,rel 0);Rocq_tLetIn(na,rel 1,sort,rel 0);Rocq_tApp(rel 0,[rel 1;sort]);Rocq_tApp(Rocq_tApp(rel 0,[rel 1]),[rel 2]);Rocq_tApp(sort,[]);Rocq_tCase(ci,pred,rel 1,[{bcontext=[na;na];bbody=rel 3};{bcontext=[];bbody=rel 2}]);Rocq_tProj(projection,rel 1);Rocq_tFix([def (rel 1)(rel 2);def sort(rel 1)],Datatypes.O);Rocq_tCoFix([def sort(rel 2)],Datatypes.O);Rocq_tArray(univ,[rel 1],rel 2,sort)]
let rng=Random.State.make[|29;731|]
let pick xs=Stdlib.List.nth xs(Random.State.int rng(Stdlib.List.length xs))
let rec term depth = if depth=0 then pick(atoms@shapes)else
 let c()=term(depth-1)in match Random.State.int rng 10 with
 |0->Rocq_tLambda(na,c(),c()) |1->Rocq_tProd(na,c(),c())
 |2->Rocq_tLetIn(na,c(),c(),c()) |3->let x=c()in Rocq_tApp(c(),[x;x;c()])
 |4->Rocq_tApp(c(),[]) |5->Rocq_tFix([def(c())(c());def(c())(c())],Datatypes.O)
 |6->Rocq_tCase(ci,{pred with pparams=[c()];preturn=c();pinvert=Some[c()]},c(),[{bcontext=[na];bbody=c()}])
 |7->Rocq_tArray(univ,[c();c()],c(),c()) |8->Rocq_tEvar(Datatypes.O,[c();c()]) |_->pick atoms
(* Independent recursive references are deliberately kept in this test module;
   only TemplateSyntaxSummary's named accessors are replaced by native getters. *)
let rec reference_literal = function
 | Rocq_tNat _ -> true
 | Rocq_tApp(f,args) -> reference_literal f || Stdlib.List.exists reference_literal args
 | Rocq_tProj(_,x) -> reference_literal x
 | Rocq_tLetIn(_,v,_,b) -> reference_literal v || reference_literal b
 | _ -> false
let rec reference_constant = function
 | Rocq_tConst _ -> true
 | Rocq_tApp(f,args) -> reference_constant f || Stdlib.List.exists reference_constant args
 | Rocq_tProj(_,x) -> reference_constant x
 | Rocq_tLetIn(_,v,_,b) -> reference_constant v || reference_constant b
 | _ -> false
let compare state t =
 require "literal metadata/reference" (TemplateSyntaxSummary.syntax_demand_literal t=reference_literal t);
 require "constant metadata/reference" (TemplateSyntaxSummary.syntax_demand_constant t=reference_constant t);
 Stdlib.List.iter(fun constant ->
  require "optimized dispatch/reference" (TemplateSyntaxSummary.syntax_demand_fast constant t=
   TemplateSyntaxSummary.syntax_demand_reference constant t)) [ (fun _->false); (fun _->true) ];
 let summary=TemplateSyntaxSummary.syntax_summary t in
 for k=0 to 15 do
  let cutoff=nat k in let expected=TemplateSyntaxSharing.syntax_supported cutoff t in
  require "proved summary/reference"(TemplateSyntaxSummary.summary_check cutoff summary=expected);
  let calls=ref 0 in
  let actual=Syntax_sharing.supported state cutoff t(fun()->incr calls;expected)in
  require "inline summary/reference"(actual=expected);
  require "bounded node avoids traversal"(!calls=0)
 done
let () =
 Syntax_sharing.with_scope(fun()->Syntax_sharing.with_state(fun state->
  Stdlib.List.iter(compare state)(atoms@shapes);
  for i=0 to 2000 do compare state(term 4);if i mod 100=0 then Gc.full_major()done;
  let n=ref Datatypes.O in for _=1 to 1048580 do n:=Datatypes.S !n done;
  let large=Rocq_tRel !n in let calls=ref 0 in
  require "oversized bound returns original result"(not(Syntax_sharing.supported state Datatypes.O large(fun()->incr calls;TemplateSyntaxSharing.syntax_supported Datatypes.O large)));
  require "oversized bound falls back"(!calls=1);
  let beyond=Datatypes.S !n in
  require "oversized supported node also falls back"(Syntax_sharing.supported state beyond large(fun()->incr calls;TemplateSyntaxSharing.syntax_supported beyond large));
  require "oversized true result used reference"(!calls=2);
  require "noncanonical spine overrides unknown bound"(not(Syntax_sharing.supported state Datatypes.O (Rocq_tApp(large,[]))(fun()->failwith"unexpected traversal")));
  require "invalid app is not closed substitution identity"(not(Syntax_sharing.supported state (nat 9) (Rocq_tApp(sort,[]))(fun()->failwith"unexpected traversal")));
  require "named variables follow supported not closedn"(Syntax_sharing.supported state Datatypes.O (Rocq_tVar(Byte_string.of_string"v"))(fun()->failwith"unexpected traversal"))));
 let calls=ref 0 in
 let observed _=incr calls; false in
 let literal=Rocq_tNat(ind,Z.of_int 1000000) in
 let open_computation=Rocq_tApp(Rocq_tConst(key,[]),[rel 0;literal]) in
 require "open terms retain literal demand" (TemplateSyntaxSummary.syntax_demand_fast observed open_computation);
 require "literal metadata avoids environment observation" (!calls=0);
 require "possible constant still observed" (not(TemplateSyntaxSummary.syntax_demand_fast observed (Rocq_tConst(key,[]))) && !calls=1);
 let graph=ref literal in
 for _=1 to 80 do graph:=Rocq_tApp(rel 0,[!graph;!graph])done;
 require "deep shared literal demand is constant time" (TemplateSyntaxSummary.syntax_demand_fast (fun _->failwith "unexpected lookup") !graph);
 Syntax_sharing.with_state(fun state->
  let traversed=ref false in
  let closed=Syntax_sharing.supported state Datatypes.O !graph(fun()->traversed:=true;false)in
  require "deep graph retains cached scope" (not closed && not !traversed));
 Printf.printf "PASS inline syntax summaries (%d reference, binder, noncanonical-spine, overflow and GC checks)\n%!" !checks
