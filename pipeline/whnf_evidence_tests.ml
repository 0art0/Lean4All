(* Observation-preservation tests; mock request bodies assert no kernel typing. *)
let force p = p.Partial.value (Obj.repr ())
let check b = if not b then failwith "WHNF reference sharing"
let raw n = Ast.cached_Rocq_tRel n
let zero = raw Datatypes.O
let one = raw (Datatypes.S Datatypes.O)
let head = one
let name = {BasicAst.binder_name=BasicAst.Rocq_nAnon; binder_relevance=BasicAst.Relevant}
let declaration = {TemplateBasicAst.decl_name=name; decl_body=None; decl_type=zero}
let whnf g t = TemplateConversionTwoContexts.Rocq_split_local (TemplateConversionPartial.Rocq_request_whnf(g,t))
let infer g t = TemplateConversionTwoContexts.Rocq_split_local (TemplateConversionPartial.Rocq_request_infer(g,t))
let result t = Obj.repr (Some t : Ast.term option)
let ret v = PFix.Rocq_o_ret v
let sequence qs =
 let rec go = function []->ret(result head)|q::tail->PFix.Rocq_o_rec(q,fun _->go tail)in go qs
let run ?(capacity=32768) children leaf =
 let root=whnf [] (raw(Datatypes.S(Datatypes.S Datatypes.O)))in
 let body q=if q==root then sequence children else leaf q in
 let reference=PartialFixpoint.computational_pfix body root in
 let shared=Whnf_evidence.share_with_limit capacity body root reference in
 shared,reference
let () =
 let child=whnf [declaration] zero in
 let calls=ref 0 in
 let shared,reference=run [child;child](fun _->incr calls;ret(result head))in
 check(force shared=result head);check(!calls=1);
 ignore(force shared);check(!calls=2); (* each force owns its own cache *)
 ignore(force reference);check(!calls=4);
 let fields=[declaration;
  {declaration with TemplateBasicAst.decl_type=one};
  {declaration with TemplateBasicAst.decl_body=Some zero};
  {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_relevance=BasicAst.Irrelevant}};
  {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed(Byte_string.of_string "x")}}]in
 calls:=0;
 let requests=Stdlib.List.map(fun d->whnf[d]zero)fields@[whnf[declaration]one]in
 let p,_=run requests(fun _->incr calls;ret(result head))in ignore(force p);check(!calls=6);
 let named n={declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed n}}in
 let x=Byte_string.of_string "x"in
 let y=Byte_string.Cons('x',Byte_string.of_string "")in
 calls:=0;let p,_=run[whnf[named x]zero;whnf[named y]zero](fun _->incr calls;ret(result head))in
 ignore(force p);check(!calls=1);
 calls:=0;
 let clone:Ast.term=Obj.obj(Obj.dup(Obj.repr zero))in
 let p,_=run[whnf[]zero;whnf[]clone](fun _->incr calls;ret(result head))in ignore(force p);check(!calls=2);
 calls:=0;let q=infer[declaration]zero in
 let p,_=run[q;q](fun _->incr calls;ret(result head))in ignore(force p);check(!calls=2);
 calls:=0;let p,_=run[child;child](fun _->incr calls;ret(Obj.repr(None:Ast.term option)))in ignore(force p);check(!calls=2);
 calls:=0;let p,_=run[child](fun _->incr calls;raise Exit)in
 for _=1 to 2 do (try ignore(force p);check false with Exit->())done;check(!calls=2);
 let constant value _=ret(result value)in
 let p=PartialFixpoint.computational_pfix(constant zero)child in
 check(force(Whnf_evidence.share(constant zero)child p)=result zero);
 let p=PartialFixpoint.computational_pfix(constant one)child in
 check(force(Whnf_evidence.share(constant one)child p)=result one);
 calls:=0;
 let guarded _=incr calls;PFix.Rocq_o_grd((Partial.p_ret()).Partial.defined,fun _->ret(result head))in
 let p,_=run[child;child]guarded in ignore(force p);check(!calls=1);
 calls:=0;let q1=whnf[]zero and q2=whnf[]one in
 let q3=whnf[declaration]one in
 let p,_=run ~capacity:2 [q1;q2;q3;q1](fun _->incr calls;ret(result head))in ignore(force p);check(!calls=4);
 let weak=Weak.create 1 in
 let leaf _=let value=Ast.cached_Rocq_tApp zero [one;zero]in Weak.set weak 0(Some value);ret(result value)in
 let p,_=run[child]leaf in ignore(force p);
 Gc.full_major();Gc.full_major();check(Weak.get weak 0=None);
 (* A doubled request DAG has exponentially many paths, but only 30 observations. *)
 let nodes=Array.make 31 child in
 for i=1 to 30 do nodes.(i)<-whnf[] (raw(let rec n k=if k=0 then Datatypes.O else Datatypes.S(n(k-1))in n(i+5)))done;
 calls:=0;
 let body q=incr calls;let rec find i=if i=0 then ret(result head)else if q==nodes.(i)then sequence[nodes.(i-1);nodes.(i-1)]else find(i-1)in find 30 in
 let reference=PartialFixpoint.computational_pfix body nodes.(30)in
 ignore(force(Whnf_evidence.share body nodes.(30)reference));check(!calls=31);
 print_endline "PASS exact scoped WHNF observations (contexts, scopes, failures, capacity and DAGs)"
