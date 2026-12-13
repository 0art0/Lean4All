(* Distributed under the terms of the MIT license. *)
open Ast
open Kernames
let checks=ref 0
let require label yes=incr checks;if not yes then failwith ("syntax sharing: "^label)
let same a b=TemplateSyntaxEquality.eqb_template_term a b
let rec nat n=if n=0 then Datatypes.O else Datatypes.S(nat(n-1))
let name i=Byte_string.of_string ("v"^string_of_int i)
let key i=(MPfile [Byte_string.of_string "SharingTests"],name i)
let ind={inductive_mind=key 0;inductive_ind=Datatypes.O}
let binder={BasicAst.binder_name=BasicAst.Rocq_nAnon;BasicAst.binder_relevance=BasicAst.Relevant}
let sort=Rocq_tSort Universes.Sort.type1
let universe=match Universes.Sort.type1 with Universes.Sort.Rocq_sType u->u|_->assert false
let rel i=Rocq_tRel(nat i)
let literal n=Rocq_tNat(ind,Z.of_int n)
let def ty body arg={TemplateBasicAst.dname=binder;dtype=ty;dbody=body;rarg=nat arg}
let predicate={puinst=[];pparams=[rel 0;sort];pcontext=[binder;binder];preturn=rel 3;pinvert=Some[rel 1;rel 2]}
let ci={BasicAst.ci_ind=ind;ci_npar=Datatypes.O;ci_relevance=BasicAst.Relevant}
let proj={proj_ind=ind;proj_npars=Datatypes.O;proj_arg=Datatypes.O}
let atoms=[rel 0;rel 1;rel 7;Rocq_tVar(name 0);sort;Rocq_tConst(key 2,[]);Rocq_tInd(ind,[]);Rocq_tConstruct(ind,nat 1,[]);Rocq_tInt(Uint63.of_int 17);Rocq_tFloat(Float64.of_float(-0.));Rocq_tString(Pstring.unsafe_of_string "\000\195\169");literal 0;literal 73;Rocq_tNat(ind,Z.shift_left Z.one 4096)]
let shapes=[Rocq_tEvar(nat 3,[rel 0;rel 2]);Rocq_tCast(rel 0,BasicAst.Cast,sort);Rocq_tProd(binder,rel 0,rel 1);Rocq_tLambda(binder,rel 0,rel 1);Rocq_tLetIn(binder,rel 0,sort,rel 2);Rocq_tApp(rel 0,[rel 1;rel 3]);Rocq_tApp(Rocq_tApp(rel 0,[rel 1]),[rel 2]);Rocq_tApp(rel 0,[]);Rocq_tCase(ci,predicate,rel 0,[{bcontext=[binder;binder];bbody=rel 3};{bcontext=[];bbody=rel 0}]);Rocq_tProj(proj,rel 0);Rocq_tFix([def sort (rel 0) 0;def (rel 1) (rel 3) 1],nat 1);Rocq_tCoFix([def sort (rel 0) 0;def (rel 1) (rel 3) 1],nat 1);Rocq_tArray(universe,[rel 0;rel 1],rel 2,sort)]
let random=Random.State.make [|731;19|]
let pick xs=Stdlib.List.nth xs (Random.State.int random (Stdlib.List.length xs))
let rec term depth=
 if depth=0 then pick atoms else
 let child()=term(depth-1) in match Random.State.int random 11 with
 |0->Rocq_tLambda(binder,child(),child())
 |1->Rocq_tProd(binder,child(),child())
 |2->Rocq_tLetIn(binder,child(),child(),child())
 |3->let x=child() in Rocq_tApp(child(),[x;x;child()])
 |4->Rocq_tProj(proj,child())
 |5->Rocq_tFix([def (child()) (child()) 0;def(child())(child())1],nat 1)
 |6->Rocq_tCase(ci,{predicate with pparams=[child()];preturn=child();pinvert=Some[child()]},child(),[{bcontext=[binder;binder];bbody=child()}])
 |7->Rocq_tArray(universe,[child();child()],child(),child())
 |8->Rocq_tEvar(nat 2,[child();child()])
 |_->pick (atoms@shapes)
let compare t=
 Stdlib.List.iter(fun k ->
  Stdlib.List.iter(fun amount -> require "lift/reference" (same (TemplateSyntaxSharing.shared_lift(nat amount)(nat k)t) (Ast.lift(nat amount)(nat k)t))) [0;1;3];
  Stdlib.List.iter(fun args -> require "subst/reference" (same (TemplateSyntaxSharing.shared_subst args (nat k)t) (Ast.subst args (nat k)t))) [ [];[literal 2];[rel 1;Rocq_tLambda(binder,sort,rel 3)];[pick atoms;pick shapes] ]) [0;1;3]
let ()=
 Stdlib.List.iter compare (atoms@shapes);
 Syntax_sharing.with_scope(fun()->for _=1 to 500 do compare(term 3) done);
 let universe_variable=Universes.Universe.make (Universes.Level.Rocq_lvar Datatypes.O,Datatypes.O) in
 let polymorphic=Rocq_tApp(Rocq_tConst(key 17,[universe_variable]),[Rocq_tSort(Universes.Sort.Rocq_sType universe_variable)]) in
 Syntax_sharing.with_scope(fun()->Stdlib.List.iter(fun u->
  let actual=TemplateSyntaxSharing.shared_instance u polymorphic in
  require "universe instance/reference" (same actual (Ast.subst_instance_constr u polymorphic))) [[];[universe];[universe_variable];[universe]]);
 let closed=Rocq_tLambda(binder,sort,rel 0) in
 require "closed canonical substitution preserves identity" (TemplateSyntaxSharing.shared_subst [literal 1] Datatypes.O closed == closed);
 require "closed lift preserves identity" (TemplateSyntaxSharing.shared_lift(nat 3) Datatypes.O closed == closed);
 for _=1 to 2500 do compare(term 4) done;
 Syntax_sharing.with_scope(fun()->
  let input=Rocq_tApp(rel 0,[rel 1]) in
  for i=0 to 9000 do
   let arguments=[literal i] in
   require "bounded-cache eviction/reference"
    (same (TemplateSyntaxSharing.shared_subst arguments Datatypes.O input) (Ast.subst arguments Datatypes.O input))
  done;
  Gc.full_major();
  require "post-eviction reference" (same (TemplateSyntaxSharing.shared_lift(nat 2)(nat 1)input) (Ast.lift(nat 2)(nat 1)input)));
 let nested=Rocq_tApp(Rocq_tApp(rel 0,[rel 1]),[rel 2]) in
 require "empty substitution retains application normalization" (same (TemplateSyntaxSharing.shared_subst [] Datatypes.O nested) (Rocq_tApp(rel 0,[rel 1;rel 2])));
 let leaf=Rocq_tApp(Rocq_tVar(name 1),[rel 2]) in
 Syntax_sharing.with_state (fun state ->
   let calls=ref 0 in
   let lifted t n k = Syntax_sharing.node_lift state (nat n) (nat k) t
     (fun () -> incr calls; Ast.lift (nat n) (nat k) t) in
   let substituted t args k = Syntax_sharing.node_subst state args (nat k) t
     (fun () -> incr calls; Ast.subst args (nat k) t) in
   let a=lifted leaf 1 0 in
   ignore (lifted leaf 2 0); ignore (lifted leaf 1 1);
   require "nonadjacent lift with amount and depth" (lifted leaf 1 0 == a && !calls=3);
   let arg=literal 7 in
   let b=substituted leaf [arg] 2 in
   ignore (substituted leaf [literal 8] 2); ignore (substituted leaf [arg] 1);
   require "nonadjacent subst with arguments and depth"
     (substituted leaf [arg] 2 == b && !calls=6);
   require "lift at the closedness cutoff" (lifted leaf 1 3 == leaf && !calls=6));
 let shared=Rocq_tApp(Rocq_tVar(name 2),[leaf;leaf]) in
 begin match TemplateSyntaxSharing.shared_lift (nat 1) Datatypes.O shared with
 |Rocq_tApp(_,[a;b])->require "shared transformed children" (a==b)
 |_->failwith "syntax sharing: shape"
 end;
 let result=Syntax_sharing.with_scope(fun()->
  let argument=literal 8 in
  let a=TemplateSyntaxSharing.shared_subst [argument] Datatypes.O shared in
  let b=TemplateSyntaxSharing.shared_subst [argument] Datatypes.O shared in
  require "scoped results agree" (same a b);
  require "scoped result sharing" (a==b);
  let z=TemplateSyntaxSharing.shared_lift Datatypes.O (nat 17) shared in
  require "identity lifting preserves original" (z==shared);a) in
 require "scope releases state" (!(Syntax_sharing.active)=None);
 (try Syntax_sharing.with_scope(fun()->raise Exit) with Exit->());
 require "exception releases state" (!(Syntax_sharing.active)=None);
 Gc.full_major();require "result survives cache lifetime" (same result (Ast.subst [literal 8] Datatypes.O shared));
 Printf.printf "PASS syntax sharing (%d exact-operation, binder, DAG and scope checks)\n%!" !checks

let () =
  let open Syntax_sharing in
  let x = Rocq_tRel (nat 4) and y = Rocq_tRel (nat 5) in
  let visits = ref 0 in
  let check () =
    require "distinct indices" (not (compare_terms x y (fun () -> incr visits; false))) in
  let empty () = require "comparison scope cleared" (Term_pairs.length comparisons = 0) in
  check (); empty ();
  with_scope (fun () ->
    check (); with_scope check;
    require "comparison reused" (!visits = if verify_comparisons then 3 else 2);
    require "comparison answer" (same x x && not (same x y)));
  empty ();
  (try with_scope (fun () -> check (); raise Exit) with Exit -> ());
  empty ();
  with_scope (fun () ->
    (try ignore (compare_terms x y (fun () -> raise Exit)) with Exit -> ());
    empty (); check ());
  empty ()
