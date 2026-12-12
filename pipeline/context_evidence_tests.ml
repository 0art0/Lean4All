(* Mock reference observations only; these are not kernel typing witnesses. *)
let check b = if not b then failwith "context evidence test"
let force p = p.Partial.value (Obj.repr ())
let calls = ref 0
let compute answer = { Partial.defined=(Partial.p_ret ()).Partial.defined;
 Partial.value=(fun _ -> incr calls; answer) }
let ns () = ref 0
let env, universes, sorts, instances = ns (), ns (), ns (), ns ()
let term n = Ast.cached_Rocq_tRel n
let zero=term Datatypes.O and one=term(Datatypes.S Datatypes.O)
let name relevance={BasicAst.binder_name=BasicAst.Rocq_nAnon; binder_relevance=relevance}
let decl ?(relevance=BasicAst.Relevant) ?(body=None) typ =
 {TemplateBasicAst.decl_name=name relevance; decl_body=body; decl_type=typ}
let context=[decl zero]
let run ?(e=env) ?(u=universes) ?(s=sorts) ?(i=instances) ctx answer =
 force(Context_evidence.share e u s i ctx (compute answer))
let () =
 check(run context (Some ())=Some ()); check(!calls=1);
 check(run context (Some ())=Some ()); check(!calls=1);
 check(run [decl zero] (Some ())=Some ()); check(!calls=1);
 check(run [decl one] None=None); check(!calls=2);
 (* Equal hashes but different relevance must not reuse evidence. *)
 check(run [decl ~relevance:BasicAst.Irrelevant zero] None=None); check(!calls=3);
 check(run [decl ~body:(Some zero) zero] None=None); check(!calls=4);
 check(run ~e:(ns()) context None=None); check(!calls=5);
 check(run ~u:(ns()) context None=None); check(!calls=6);
 check(run ~s:(ns()) context None=None); check(!calls=7);
 check(run ~i:(ns()) context None=None); check(!calls=8);
 (* A staged backend cannot consume the base backend's certificate. *)
 check(force(Context_evidence.share_stage env universes sorts instances context (compute None))=None);
 check(!calls=9);
 let bad=[decl one]in
 check(run bad None=None);check(run bad None=None);check(!calls=11);
 let exceptional={Partial.defined=(Partial.p_ret()).Partial.defined;
   Partial.value=(fun _ -> incr calls; failwith "reference interrupted")}in
 for _=1 to 2 do try ignore(force(Context_evidence.share env universes sorts instances bad exceptional));check false with Failure _->()done;
 check(!calls=13);
 (* The LN validator has its own fixed guard and second-stage backend. *)
 let shortcut answer = force (Context_evidence.share_shortcut env universes sorts instances
   context (compute answer)) in
 check(force(Context_evidence.share_stage env universes sorts instances context (compute (Some ())))=Some ());
 check(shortcut None=None); check(shortcut None=None); check(!calls=16);
 check(shortcut (Some ())=Some ()); check(shortcut (Some ())=Some ()); check(!calls=17);
 let saved=Weak.create 1 in
 let ()=let transient=[decl ~body:(Some one) one]in Weak.set saved 0(Some transient);ignore(run transient (Some()))in
 for _=1 to 3 do Gc.full_major()done;check(Weak.get saved 0=None);
 let named bytes = [{(decl zero) with TemplateBasicAst.decl_name=
   {BasicAst.binder_name=BasicAst.Rocq_nNamed bytes;binder_relevance=BasicAst.Relevant}}] in
 let first=named(Byte_string.of_string "same")in
 let second=named(Byte_string.Cons('s',Byte_string.of_string "ame"))in
 let before= !calls in
 check(run first (Some())=Some());check(run second (Some())=Some());check(!calls=before+1);
 check(run (named(Byte_string.of_string "different")) None=None);
 let weak_environment=Weak.create 1 in
 let ()=let temporary=ref 7 in
   let capturing_sort ()=ignore(Sys.opaque_identity temporary);true in
   Weak.set weak_environment 0(Some temporary);
   ignore(force(Context_evidence.share temporary universes capturing_sort instances context (compute(Some()))))in
 for _=1 to 3 do Gc.full_major()done;check(Weak.get weak_environment 0=None);
 let many=Array.init 600(fun k->let rec nat n=if n=0 then Datatypes.O else Datatypes.S(nat(n-1))in[decl(term(nat(k+2)))])in
 Array.iter(fun c->check(run c (Some())=Some()))many;
 check(!(Context_evidence.Reference.clears)>0);
 Context_evidence.Reference.clear();
 check(run context None=None); (* evidence was evicted, so actual failure wins *)
 print_endline "PASS context evidence (all fields/namespaces, stage separation, failure, exception, weak GC, capacity)"
