(* Distributed under the terms of the MIT license. *)
(* Exact reference observations. Canonicalizing immutable driver/signature
   constructions makes their identity stable; it does not compare functions.
   Prefix entries contain only successfully computed context-formation results,
   never term-inference or conversion answers. *)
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
        let prior=if Stdlib.List.length known<8 then known else [] in
        Env.replace entries key ((parameters,Obj.repr result)::prior); result
end
module Signatures=Canonical ()
module Completed=Canonical ()
module Worker=Canonical ()
let signatures ds compute=Signatures.share ds [] compute
let completed ds us compute=Completed.share ds [Obj.repr us] compute
let worker ds us vs vi compute=Worker.share ds [Obj.repr us;Obj.repr vs;Obj.repr vi] compute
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
   Env.replace prefixes key ((parameters,h)::(if Stdlib.List.length known<8 then known else []));h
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
let clear () = Signatures.entries |> Env.clear; Env.clear Completed.entries;
 Env.clear Worker.entries; Env.clear prefixes; Env.clear views
