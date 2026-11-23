(* Exact reference observations, not synthetic kernel typing witnesses. *)
let force p=p.Partial.value(Obj.repr())
let check x=if not x then failwith "context prefix sharing"
let calls=ref 0
let token()=ref 0
let ds,us,signatures,backend,vs,vi,guard=token(),token(),token(),token(),token(),token(),token()
let name={BasicAst.binder_name=BasicAst.Rocq_nAnon;binder_relevance=BasicAst.Relevant}
let term=Ast.cached_Rocq_tRel Datatypes.O
let decl={TemplateBasicAst.decl_name=name;decl_body=None;decl_type=term}
let raw=[decl]
let compute v=fun()->{Partial.defined=(Partial.p_ret()).Partial.defined;Partial.value=(fun _->incr calls;v)}
let run ?(e=ds) ?(u=us) ?(sort=vs) ?(s=signatures) ?(b=backend) ?(v=vi) ?(g=guard) ?(base=[]) raw result=
 force(Context_prefix.share e u s b sort v g base raw (compute result))
let ()=
 check(run raw(Some[1])=Some[1]);check(run raw(Some[1])=Some[1]);check(!calls=1);
 check(run ~s:(token()) raw None=None);check(!calls=2);
 check(run ~b:(token()) raw None=None);check(!calls=3);
 check(run ~v:(token()) raw None=None);check(!calls=4);
 check(run ~g:(token()) raw None=None);check(!calls=5);
 check(run ~base:raw raw None=None);check(!calls=6);
 let unknown=[{decl with TemplateBasicAst.decl_body=Some term}]in
 check(run unknown None=None);check(run unknown None=None);check(!calls=8);
 let bad=fun()->{Partial.defined=(Partial.p_ret()).Partial.defined;Partial.value=(fun _->incr calls;raise Exit)}in
 for _=1 to 2 do try ignore(force(Context_prefix.share ds us signatures backend vs vi guard [] unknown bad));check false with Exit->()done;
 check(!calls=10);
 let constructions=ref 0 in let factory()=incr constructions;ref 42 in
 let a=Context_prefix.worker ds us vs vi factory in
 let b=Context_prefix.worker ds us vs vi factory in
 check(a==b);check(!constructions=1);
 let c=Context_prefix.worker ds us vs (token()) factory in check(a!=c);check(!constructions=2);
 let views=ref 0 in let view()=incr views;term in
 check(Context_prefix.view ds signatures vi term view==term);
 check(Context_prefix.view ds signatures vi term view==term);check(!views=1);
 ignore(Context_prefix.view ds signatures (token()) term view);check(!views=2);
 Context_prefix.clear();check(run raw None=None);check(!calls=11);
 let previous= !calls in
 check(run ~e:(token()) raw None=None);
 check(run ~u:(token()) raw None=None);
 check(run ~sort:(token()) raw None=None);check(!calls=previous+3);
 let weak=Weak.create 1 in
 let ()=let transient=[{decl with TemplateBasicAst.decl_body=Some term}]in
 Weak.set weak 0(Some transient);ignore(run transient(Some[1]))in
 for _=1 to 3 do Gc.full_major()done;check(Weak.get weak 0=None);
 let rec nat n=if n=0 then Datatypes.O else Datatypes.S(nat(n-1))in
 let distinct=Stdlib.List.init 512(fun n->Ast.cached_Rocq_tRel(nat n))in
 Context_prefix.clear();
 Stdlib.List.iter(fun t->ignore(Context_prefix.view ds signatures vi t(fun()->t)))distinct;
 (match Context_prefix.Env.find_opt Context_prefix.views(Obj.repr ds)with
 |Some((_,table)::_)->check((Context_prefix.Terms.stats table).Hashtbl.max_bucket_length<100)
 |_->check false);
 ignore(Sys.opaque_identity distinct);
 let contexts=Stdlib.List.init 1100(fun n->[{decl with TemplateBasicAst.decl_type=Ast.cached_Rocq_tRel(nat n)}])in
 Context_prefix.clear();Stdlib.List.iteri(fun i ctx->ignore(run ctx(Some[i])))contexts;
 let before= !calls in ignore(run(Stdlib.List.hd contexts)(Some[0]));check(!calls=before+1);
 ignore(Sys.opaque_identity contexts);
 ignore(Sys.opaque_identity a);ignore(Sys.opaque_identity b);
 print_endline "PASS exact context prefixes and pure views (all inputs, failures, interruption, nonempty base, construction identity)"
