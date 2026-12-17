module ShiftedExpansion = Stdlib.Hashtbl.Make (struct
  type t = Ast.term * int * int * int
  let equal (left, ldepth, lshift, lamb) (right, rdepth, rshift, ramb) =
    left == right && ldepth = rdepth && lshift = rshift && lamb = ramb
  let hash (term, depth, shift, ambient) =
    Ast.cached_hash term lxor (((depth * 65599) + shift) * 65599 + ambient)
end)

(* Only the sequence of definition bodies affects local expansion. *)
module LocalDefinitions = Stdlib.Hashtbl.Make (struct
  type t = int * Ast.term option
  let equal (i,a) (j,b) = i=j && (match a,b with
    | None,None -> true
    | Some a,Some b -> a == b
    | _ -> false)
  let hash (i,a) = i*65599 lxor (match a with None -> 0 | Some a -> Ast.cached_hash a)
end)
let expand_definitions () =
  let local_definitions = LocalDefinitions.create 32 in
  let shared_expansions = ShiftedExpansion.create 64 in
  let definition_id tail body =
    match body with
  | None when tail = 0 -> 0
  | _ ->
    let key = tail, body in
    match LocalDefinitions.find_opt local_definitions key with
    | Some id -> id
    | None ->
        let id = LocalDefinitions.length local_definitions + 1 in
        LocalDefinitions.add local_definitions key id; id

in fun ctx k raw ->
  if k <> O then
    unfold_local_definitions_reference ctx k raw
  else
    let rec index n = function O -> n | S rest -> index (n + 1) rest in
    let rec raise_index amount relative =
      if amount = 0 then relative else raise_index (amount - 1) (S relative) in
    let declarations = Stdlib.Array.of_list ctx in
    let slot_count = Stdlib.Array.length declarations in
    if not (Stdlib.Array.exists (fun d -> d.decl_body <> None) declarations) then raw
    else
      let suffix = Stdlib.Array.make (slot_count+1) 0 in
      for i=slot_count-1 downto 0 do
        suffix.(i) <- definition_id suffix.(i+1) declarations.(i).decl_body
      done;
      if ShiftedExpansion.length shared_expansions > 524288 then
        ShiftedExpansion.reset shared_expansions;
      let cache = shared_expansions in
      let expanded = Stdlib.Hashtbl.create 32 in
      let shifted_rel = Stdlib.Hashtbl.create 32 in
      let rec resolve slot ambient body =
        let key = slot, ambient in
        match Stdlib.Hashtbl.find_opt expanded key with
        | Some result -> result
        | None ->
            let result = visit (slot + 1) ambient O body in
            Stdlib.Hashtbl.add expanded key result;
            result
      and visit shift ambient depth term =
        let cutoff = Ast.cached_summary term in
        let depth_index = index 0 depth in
        if cutoff >= 0 && cutoff <> max_int && cutoff <= depth_index then term
        else
          match term with
          | Rocq_tRel (_, _, i) ->
              let relative = if cutoff > 0 && cutoff <> max_int then cutoff - 1 else index 0 i in
              if relative < depth_index then term
              else
                let slot = relative - depth_index + shift in
                let unchanged () =
                  let extra = shift + ambient in
                  if extra = 0 then term
                  else
                    let key = relative + extra in
                    match Stdlib.Hashtbl.find_opt shifted_rel key with
                    | Some result -> result
                    | None ->
                        let result = Ast.cached_Rocq_tRel (raise_index extra i) in
                        Stdlib.Hashtbl.add shifted_rel key result;
                        result in
                if slot >= slot_count then unchanged ()
                else (match declarations.(slot).decl_body with
                      | None -> unchanged ()
                      | Some body -> resolve slot (ambient + depth_index) body)
          | _ ->
              (* From this point free references use the suffix starting at
                 shift. Untouched references move by shift + ambient. *)
              let key = term, depth_index, suffix.(shift), shift + ambient in
              match ShiftedExpansion.find_opt cache key with
              | Some result -> result
              | None ->
                  let recur = visit shift ambient in
                  let result =
                    match term with
                    | Rocq_tApp (_, _, head, args) ->
                        Ast.mkApps (recur depth head) (Stdlib.List.map (recur depth) args)
                    | _ ->
                        TemplateLNKernelReadback.TemplateLNKernelReadback.map_free_step
                          recur (fun i -> i) depth term in
                  ShiftedExpansion.add cache key result;
                  result
      in
      visit 0 0 O raw

let expansion = ref unfold_local_definitions_reference
let unfold_local_definitions ctx k raw = !expansion ctx k raw
let with_expansion run =
  let previous = !expansion in
  let worker = lazy (expand_definitions ()) in
  expansion := (fun ctx k raw -> (Lazy.force worker) ctx k raw);
  Fun.protect ~finally:(fun () -> expansion := previous) run
