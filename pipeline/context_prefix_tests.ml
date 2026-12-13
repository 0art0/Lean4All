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
let test_inference () =
 let n = ref 0 in
 let infer ?(e=ds) ?(u=us) ?(s=signatures) ?(b=backend) ?(sort=vs)
     ?(instance=vi) ?(g=guard) ?(subject=term) ?(locals=raw) answer =
   force (Context_prefix.infer_terms e u s b sort instance g subject locals
     (fun () -> incr n; Partial.p_ret answer))
 in
 let positive () = check (infer (Some term) = Some term) in
 positive (); positive (); check (!n=2);
 Whnf_memo.with_scope (fun () ->
   check (infer None=None); check (infer None=None); check (!n=4);
   positive (); positive ();
   check (!n = (if !Whnf_memo.check || not Ln_declaration_memo.enabled then 6 else 5));
   let before = !n in
   check (infer ~e:(token()) None=None);
   check (infer ~u:(token()) None=None);
   check (infer ~s:(token()) None=None);
   check (infer ~b:(token()) None=None);
   check (infer ~sort:(token()) None=None);
   check (infer ~instance:(token()) None=None);
   check (infer ~g:(token()) None=None);
   check (infer ~subject:(Ast.cached_Rocq_tRel (Datatypes.S Datatypes.O)) None=None);
   check (infer ~locals:[{decl with TemplateBasicAst.decl_body=Some term}] None=None);
   check (!n=before+9));
 Whnf_memo.with_scope (fun () -> check (infer None=None))

let ()=test_inference ()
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
 let policy=token() in
 let stage ?(validate=policy) ?(e=ds) ?(u=us) ?(sort=vs) ?(instance=vi) ?(g=guard) ()=
   Context_prefix.staged_worker validate e u sort instance g factory in
 let staged=stage() in
 check(staged!=a && staged==stage()); check(!constructions=3);
 check(staged!=stage ~validate:(token()) ());
 check(staged!=stage ~e:(token()) ());
 check(staged!=stage ~u:(token()) ());
 check(staged!=stage ~sort:(token()) ());
 check(staged!=stage ~instance:(token()) ());
 check(staged!=stage ~g:(token()) ());
 check(!constructions=9);
 let views=ref 0 in let view()=incr views;term in
 check(Context_prefix.view ds signatures vi term view==term);
 check(Context_prefix.view ds signatures vi term view==term);check(!views=1);
 ignore(Context_prefix.view ds signatures (token()) term view);check(!views=2);
 Context_prefix.clear();check(staged!=stage());check(run raw None=None);check(!calls=11);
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
 (* Pure context hints reuse exact immutable inputs, including equal rebuilt
    lists, but must recompute on changes and never retain an interrupted call. *)
 Context_prefix.clear();
 let hint_calls=ref 0 in
 let predicate ctx ()=incr hint_calls;
   Stdlib.List.exists(fun d->d.TemplateBasicAst.decl_type==term)ctx in
 let hint ctx=Context_prefix.complex_context ctx (predicate ctx)in
 check(hint raw);check(hint raw);check(hint [decl]);
 check(!hint_calls=(if Context_prefix.complex_check_hits then 3 else 1));
 let changed=[{decl with TemplateBasicAst.decl_type=Ast.cached_Rocq_tRel(Datatypes.S Datatypes.O)}]in
 check(not(hint changed));
 let before= !hint_calls in check(not(hint changed));
 check(!hint_calls=before+(if Context_prefix.complex_check_hits then 1 else 0));
 let body_changed=[{decl with TemplateBasicAst.decl_body=Some term}]in
 let before= !hint_calls in check(hint body_changed);check(!hint_calls=before+1);
 let other=[{decl with TemplateBasicAst.decl_name={name with BasicAst.binder_relevance=BasicAst.Irrelevant}}]in
 let before= !hint_calls in check(hint other);check(!hint_calls=before+1);
 let fresh=[{decl with TemplateBasicAst.decl_type=Ast.cached_Rocq_tRel(Datatypes.S(Datatypes.S Datatypes.O))}]in
 let interrupted ()=incr hint_calls;raise Exit in
 let before= !hint_calls in
 for _=1 to 2 do try ignore(Context_prefix.complex_context fresh interrupted);check false with Exit->()done;
 check(!hint_calls=before+2);
 let weak_hint=Weak.create 1 in
 let ()=let transient=[{decl with TemplateBasicAst.decl_body=Some term;
   decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed(Byte_string.of_string "transient-hint")}}]in
   Weak.set weak_hint 0(Some transient);ignore(hint transient)in
 for _=1 to 3 do Gc.full_major()done;check(Weak.get weak_hint 0=None);
 Context_prefix.clear();Stdlib.List.iter(fun ctx->ignore(hint ctx))contexts;
 let before= !hint_calls in ignore(hint(Stdlib.List.hd contexts));check(!hint_calls=before+1);
 Context_prefix.clear();let before= !hint_calls in ignore(hint raw);check(!hint_calls=before+1);
 print_endline "PASS exact context prefixes, pure views and weak syntax hints"

(* A recursive probe can reuse both Boolean answers. A new comparator may
   capture different policies, so the replay table must not escape it. *)
let () =
 let count=ref 0 in
 let n=Datatypes.S Datatypes.O in
 let other=Ast.cached_Rocq_tRel n in
 let call cache fuel ctx x y v =
   Ln_argument_memo.share cache fuel ctx x y (fun () -> incr count;v) in
 Ln_argument_memo.with_arguments (fun cache ->
   check(call cache n raw term other true);
   check(call cache n [decl] term other true);
   check(!count=(if !Whnf_memo.check then 2 else 1));
   check(not(call cache n raw other term false));
   check(not(call cache n raw other term false));
   check(!count=(if !Whnf_memo.check then 4 else 2));
   check(not(call cache Datatypes.O raw term other false));
   check(not(call cache n [] term other false));
   check(not(call cache n [{decl with TemplateBasicAst.decl_body=Some other}] term other false));
   for _=1 to 2 do
     try ignore(Ln_argument_memo.share cache n raw term term (fun ()->raise Exit));check false
     with Exit -> () done);
 Ln_argument_memo.with_arguments (fun cache -> check(not(call cache n raw term other false)));
 print_endline "PASS scoped LN argument comparison"

let () =
  let count = ref 0 in
  let n = Datatypes.S Datatypes.O in
  let other = Ast.cached_Rocq_tRel n in
  let compute result () = incr count; result in
  Ln_renaming_memo.with_renaming (fun cache ->
    let call depth input output =
      check (Ln_renaming_memo.share cache depth input (compute output) == output)
    in
    call n term other;
    call n term other;
    check (!count = (if !Whnf_memo.check then 2 else 1));
    call Datatypes.O term term;
    call n other term;
    (try ignore (Ln_renaming_memo.share cache Datatypes.O other (fun () -> raise Exit));
         check false with Exit -> ());
    call Datatypes.O other other;
    (try Ln_renaming_memo.with_renaming (fun inner ->
       check (Ln_renaming_memo.share inner n term (compute term) == term);
       raise Exit) with Exit -> ());
    call n term other;
    term) |> ignore;
  let fresh = Ln_renaming_memo.with_renaming (fun cache ->
    Ln_renaming_memo.share cache n term (compute term)) in
  check (fresh == term);
  print_endline "PASS scoped LN renaming"

let () =
  let other = Ast.cached_Rocq_tRel (Datatypes.S Datatypes.O) in
  let calls = ref 0 in
  let hint raw = Context_prefix.character_demand raw (fun () ->
    incr calls; raw == other) in
  let probe () =
    check (not (hint term)); check (not (hint term));
    check (hint other); check (hint other)
  in
  probe (); check (!calls = 4);
  Whnf_memo.with_scope probe;
  Whnf_memo.with_scope probe;
  check (!calls = if !Whnf_memo.check then 12 else 8)
