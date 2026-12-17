(* Name rendering depends only on the exact sequence of string and number
   components. Generated references often rebuild the same name, so physical
   identity alone would retain long chains of equal keys. *)
module Names = Hashtbl.Make (struct
  type t = LeanQuotient.lean_name
  let equal a b = a == b || LeanQuotient.name_eqb a b
  (* A bounded structural hash loses the distinguishing suffixes of
     long names. Mix the bytes of every component, including the last. *)
  let hash name =
    let h = ref 5381 in
    let mix x = h := (!h * 65599) lxor x in
    Stdlib.List.iter (function
      | LeanQuotient.NStr s ->
          mix 1; Byte_string.iter (fun c -> mix (Char.code c)) s
      | LeanQuotient.NNum n -> mix 2; mix (Hashtbl.hash n)) name;
    !h land max_int
end)

type entry = {
  rendered : Kernames.kername;
  mutable keys : (bool * BinNums.rocq_N * Kernames.kername) list;
}

let current : entry Names.t option ref = ref None

let share name compute =
  match !current with
  | None -> Lean_name_key_cache.share name compute
  | Some cache ->
      match Names.find_opt cache name with
      | Some entry -> entry.rendered
      | None ->
          let key = compute () in
          if Names.length cache >= 524288 then Names.clear cache;
          Names.add cache name { rendered = key; keys = [] };
          key

(* Ordinary constants and recursors use different module paths. On a
   miss the extracted constructor calls [share] to render the name. *)
let kernel_key recursive compute name mask =
  match !current with
  | None -> compute name mask
  | Some cache ->
      let rec find = function
        | (r, m, key) :: rest ->
            if recursive = r && BinNat.N.eqb mask m then key else find rest
        | [] ->
            let key = compute name mask in
            let entry = Names.find cache name in
            let older = if Stdlib.List.length entry.keys < 8 then entry.keys else [] in
            entry.keys <- (recursive, mask, key) :: older;
            key
      in
      match Names.find_opt cache name with
      | None -> find []
      | Some entry -> find entry.keys

let with_scope run =
  let previous = !current in
  current := Some (Names.create 4096);
  Fun.protect ~finally:(fun () -> current := previous) run
