(* Distributed under the terms of the MIT license. *)
(* Exact reference observations. Canonicalizing immutable driver/signature
   constructions makes their identity stable; it does not compare functions.
   Prefix entries contain only successfully computed context-formation results,
   never term-inference or conversion answers. *)
(* Retain the distinct validator closures in a 24-stage arithmetic
   check, including the outer guard and the base worker. Clearing these
   buckets mid-check repeats validation of all preceding certificates. *)
let validator_capacity = 64

module Env = Context_evidence.Environments
let same a b = try Stdlib.List.for_all2 ( == ) a b with Invalid_argument _ -> false
module Canonical () = struct
  let entries : (Obj.t list * Obj.t) list Env.t = Env.create 8
  let share environment parameters compute =
    let key=Obj.repr environment in
    let known=match Env.find_opt entries key with Some x->x|None->[] in
    match Stdlib.List.find_opt (fun (p,_) -> same p parameters) known with
    | Some (_,v) -> Obj.obj v
    | None ->
        let result=compute () in
        if Env.length entries>=8 then Env.clean entries;
        if Env.length entries>=8 then Env.clear entries;
        let prior=if Stdlib.List.length known < validator_capacity then known else [] in
        Env.replace entries key ((parameters,Obj.repr result)::prior); result
end
module Signatures=Canonical ()
module Completed=Canonical ()
module Worker=Canonical ()
module Staged_worker=Canonical ()
let signatures ds compute=Signatures.share ds [] compute
let completed ds us compute=Completed.share ds [Obj.repr us] compute
let worker ds us vs vi compute=Worker.share ds [Obj.repr us;Obj.repr vs;Obj.repr vi] compute
(* This driver captures both the context validation policy and the recursive
   guard. Keep its namespace separate from the first-stage worker. *)
let staged_worker validate ds us vs vi guard compute =
 Staged_worker.share ds [Obj.repr validate;Obj.repr us;Obj.repr vs;Obj.repr vi;Obj.repr guard] compute
module Contexts = Ephemeron.K1.Make (Context_evidence.Context)
let prefixes : (Obj.t list * Obj.t Contexts.t) list Env.t=Env.create 8
let prefix_hits=ref 0 and prefix_misses=ref 0
let prefix_bucket ds parameters =
 let key=Obj.repr ds in
 let known=match Env.find_opt prefixes key with Some x->x|None->[] in
 match Stdlib.List.find_opt(fun(k,_)->same k parameters)known with
 |Some(_,h)->h
 |None->
   if Env.length prefixes>=8 then Env.clean prefixes;
   if Env.length prefixes>=8 then Env.clear prefixes;
   let h=Contexts.create 32 in
   Env.replace prefixes key ((parameters,h)::(if Stdlib.List.length known < validator_capacity then known else []));h
let share ds us sigs backend vs vi guard base raw compute =
 let reference=compute () in
 if base<>[] then reference else
 {reference with Partial.value=(fun ready->
   let cache=prefix_bucket ds [Obj.repr us;Obj.repr sigs;Obj.repr backend;
      Obj.repr vs;Obj.repr vi;Obj.repr guard] in
   match Contexts.find_opt cache raw with
   |Some result->incr prefix_hits; Obj.obj result
   |None->incr prefix_misses;let result=reference.Partial.value ready in
     (match result with None->()|Some _->
       if Contexts.length cache>=1024 then Contexts.clean cache;
       if Contexts.length cache>=1024 then Contexts.clear cache;
       Contexts.replace cache raw (Obj.repr result));result)}
(* The staged validator infers many of the same subterms when checking
   different projections. Keep these results separate from context formation
   and LN inference. The replay key includes the complete raw context, the
   term, the staged environment and all five policy arguments. Only a
   successful inference can be reused within the current declaration. *)
module Direct_inference = Ln_declaration_memo.Make (struct
  type t = Ast.term option
  let name = "direct inference"
  let keep = Stdlib.Option.is_some
  let equal = Whnf_memo.same_answer
end)

let infer_terms ds us signatures backend vs vi guard term context compute =
  if not Ln_declaration_memo.enabled then compute ()
  else Direct_inference.share ds us context
    [Obj.repr signatures; Obj.repr backend; Obj.repr vs; Obj.repr vi; Obj.repr guard]
    term None compute

module Terms=Ephemeron.K1.Make(struct
 type t=Ast.term
 let equal a b=a==b
 let hash t=Hashtbl.hash_param 4 12 t
end)
let views : (Obj.t list * Ast.term Terms.t) list Env.t=Env.create 8
let view ds sigs vi raw compute =
 let key=Obj.repr ds and parameters=[Obj.repr sigs;Obj.repr vi]in
 let known=match Env.find_opt views key with Some x->x|None->[]in
 let cache=match Stdlib.List.find_opt(fun(k,_)->same k parameters)known with
 |Some(_,h)->h
 |None->
   if Env.length views>=8 then Env.clean views;
   if Env.length views>=8 then Env.clear views;
   let h=Terms.create 64 in
   Env.replace views key ((parameters,h)::(if Stdlib.List.length known<4 then known else []));h in
 match Terms.find_opt cache raw with Some value->value|None->
 let value=compute()in
 if Terms.length cache>=100000 then Terms.clean cache;
 if Terms.length cache>=100000 then Terms.clear cache;
 Terms.replace cache raw value;value
(* One fixed, environment-independent syntax predicate: does a binder type
   have an exported Complex head? Its answer only schedules reference work.
   The caller always supplies the original predicate on this exact context;
   neither the thunk nor typing/conversion answers are stored. Weak keys avoid
   retaining contexts between declarations. The one-entry weak fast path
   avoids repeatedly hashing the same context during recursive inference. *)
let complex_hints : bool Contexts.t = Contexts.create 32
let complex_recent = Weak.create 1
let complex_recent_answer = ref false
let complex_check_hits = Sys.getenv_opt "ROCQ4ALL_WHNF_MEMO_CHECK" = Some "1"
let complex_context context compute =
 let cached = match Weak.get complex_recent 0 with
 | Some previous when previous == context -> Some !complex_recent_answer
 | _ -> Contexts.find_opt complex_hints context in
 let answer = match cached with
 | Some answer ->
   if complex_check_hits && compute () <> answer then begin
    prerr_endline "complex-context syntax hint mismatch"; exit 4
   end;
   answer
 | None ->
   let answer=compute () in
   if Contexts.length complex_hints>=1024 then Contexts.clean complex_hints;
   if Contexts.length complex_hints>=1024 then Contexts.clear complex_hints;
   Contexts.replace complex_hints context answer;answer in
 Weak.set complex_recent 0 (Some context);complex_recent_answer:=answer;answer
let clear () = Signatures.entries |> Env.clear; Env.clear Completed.entries;
 Env.clear Worker.entries; Env.clear Staged_worker.entries; Env.clear prefixes; Env.clear views;
 Contexts.clear complex_hints; Weak.set complex_recent 0 None

(* The character hint is a pure predicate on syntax. Recursive calls can
   reach the same application through many different instance arguments.
   Only completed Boolean observations within this declaration are shared. *)
module Character_terms = Hashtbl.Make (struct
  type t = Ast.term
  let equal t u = t == u
  let hash = Syntax_sharing.hash
end)
let character_hints : bool Character_terms.t = Character_terms.create 1024
let () = Whnf_memo.on_scope_end (fun () -> Character_terms.clear character_hints)

let character_demand term compute =
  match !Whnf_memo.active with
  | None -> compute ()
  | Some _ ->
    match Character_terms.find_opt character_hints term with
    | Some answer ->
        if !Whnf_memo.check && compute () <> answer then
          failwith "character demand replay mismatch";
        answer
    | None ->
        let answer = compute () in
        if Character_terms.length character_hints >= 131_072 then
          Character_terms.clear character_hints;
        Character_terms.replace character_hints term answer;
        answer
