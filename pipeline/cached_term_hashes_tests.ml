(* Distributed under the terms of the MIT license. *)
open Datatypes
open Ast
let checks=ref 0
let check name condition=incr checks;if not condition then failwith name
let rec nat n=if n=0 then O else S(nat(n-1))
let eq=TemplateSyntaxEquality.eqb_template_term
let na={BasicAst.binder_name=BasicAst.Rocq_nAnon;binder_relevance=BasicAst.Relevant}
let sort=Ast.cached_Rocq_tSort Universes.Sort.type1
let rel n=Ast.cached_Rocq_tRel(nat n)
let ()=
 let a=rel 0 and b=rel 1 in
 let p=Ast.cached_Rocq_tProd na sort a in
 check "read inline field"(Syntax_sharing.hash p=Ast.cached_hash p);
 (* Different logical terms with deliberately colliding cache metadata must
    never share a transformation result or become syntactically equal. *)
 let a=Ast.Rocq_tProd(0,Ast.cached_summary (Ast.cached_Rocq_tProd na sort a),na,sort,a)and b=Ast.Rocq_tProd(0,Ast.cached_summary (Ast.cached_Rocq_tProd na sort b),na,sort,b)in
 check "hash collision is not equality"(not(eq a b));
 Syntax_sharing.with_scope(fun()->Syntax_sharing.with_state(fun state->
  for i=0 to 1000 do
   let n=nat(i mod 5)and k=nat(i mod 3)in
   let x=Syntax_sharing.lift state n k a(fun()->Ast.lift n k a)in
   let y=Syntax_sharing.lift state n k b(fun()->Ast.lift n k b)in
   check "exact first lift key"(eq x(Ast.lift n k a));
   check "exact second lift key"(eq y(Ast.lift n k b));
   let args=[rel(i mod 3)]in
   let x=Syntax_sharing.subst state args k a(fun()->Ast.subst args k a)in
   let y=Syntax_sharing.subst state args k b(fun()->Ast.subst args k b)in
   check "exact first substitution key"(eq x(Ast.subst args k a));
   check "exact second substitution key"(eq y(Ast.subst args k b))
  done));
 (* Hashes are representation metadata, not part of reference syntax. *)
 check "metadata ignored"(eq a(Ast.Rocq_tProd(max_int,Ast.cached_summary a,na,sort,rel 0)));
 let root=ref sort in
 for _=1 to 100000 do root:=Ast.cached_Rocq_tApp !root [!root;!root]done;
 let h=Ast.cached_hash !root in
 for _=1 to 100000 do check "constant-time deep DAG hash"(Ast.cached_hash !root=h)done;
 let weak=Weak.create 1 in
 (let t=Ast.cached_Rocq_tLambda na sort(rel 0)in Weak.set weak 0(Some t);ignore(Ast.cached_hash t));
 Gc.full_major();Gc.full_major();
 check "hash metadata retains no nodes"(not(Weak.check weak 0));
 Printf.printf "PASS inline term hashes (%d collision, exact-operation, DAG and GC checks)\n%!" !checks
