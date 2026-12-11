(* Distributed under the terms of the MIT license. *)

open Kernames

(* The two tables mirror membership for the supported module paths in
   [anchor]. Only an update from that exact persistent set advances the
   mirror. All other sets and paths use the reference operation. *)
type scope = {
  mutable anchor : KernameSet.t;
  direct : (string, unit) Hashtbl.t;
  recursors : (string, unit) Hashtbl.t;
}

let active = ref None
let mode = Sys.getenv_opt "ROCQ4ALL_LEAN_DONE_INDEX"
let verify = mode = Some "check"
let direct_path = Byte_string.of_string "LeanDirect"
let recursive_path = Byte_string.of_string "Rec"

let table scope = function
  | MPfile [path] when Byte_string.eqb path direct_path -> Some scope.direct
  | MPdot (MPfile [path], sub)
      when Byte_string.eqb path direct_path && Byte_string.eqb sub recursive_path ->
    Some scope.recursors
  | _ -> None

let with_scope run =
  if mode = Some "0" then run () else
    let previous = !active in
    active := Some {
      anchor = KernameSet.empty;
      direct = Hashtbl.create 1024;
      recursors = Hashtbl.create 64;
    };
    Fun.protect ~finally:(fun () -> active := previous) run

let add ((path, id) as key) names =
  let result = KernameSet.add key names in
  (match !active with
  | Some scope when names == scope.anchor ->
    let target = table scope path in
    Option.iter (fun names -> Hashtbl.replace names (Byte_string.to_string id) ()) target;
    scope.anchor <- result
  | _ -> ());
  result

let mem ((path, id) as key) names =
  match !active with
  | Some scope when names == scope.anchor ->
    (match table scope path with
    | None -> KernameSet.mem key names
    | Some names_in_path ->
      let found = Hashtbl.mem names_in_path (Byte_string.to_string id) in
      if verify && found <> KernameSet.mem key names then
        failwith "completed-name index mismatch";
      found)
  | _ -> KernameSet.mem key names
