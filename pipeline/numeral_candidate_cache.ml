(* Distributed under the terms of the MIT license. *)
(* Never cache a typing or conversion decision. These values are observations
   of arithmetic_size_candidate_reference, constrained by a proof at the Rocq
   call site. The declaration list, names, instances and numerals are immutable. *)
module Environments = Ephemeron.K1.Make (Declaration_index_cache.Key)
module Recent = Ephemeron.K1.Make (struct
  type t = Ast.Env.global_declarations
  let equal left right = left == right
  let hash _ = 0
end)
type candidate = (Kernames.inductive * Z.t) option
type entry = {
  mutable values : (Universes.Instance.t * candidate) list Kernames.KernameMap.t;
  mutable count : int;
}
let environment_capacity = 8
let candidate_capacity = 2048
let environments : entry Environments.t = Environments.create environment_capacity
let recent : entry Recent.t = Recent.create 1
let get declarations =
  match Recent.find_opt recent declarations with
  | Some entry -> entry
  | None ->
      let entry = match Environments.find_opt environments declarations with
        | Some entry -> entry
        | None ->
            (* Bound the entire cache, even while every old prefix is live. *)
            if Environments.length environments >= environment_capacity then
              Environments.clear environments;
            let entry = { values = Kernames.KernameMap.empty; count = 0 } in
            Environments.replace environments declarations entry;
            entry in
      Recent.clear recent;
      Recent.replace recent declarations entry;
      entry
let share declarations raw compute =
  match raw with
  | Ast.Rocq_tConst (key, instance) ->
      let entry = get declarations in
      let known = match Kernames.KernameMap.find key entry.values with
        | None -> [] | Some values -> values in
      (match Stdlib.List.find_opt (fun (u, _) ->
          u == instance || Universes.Instance.eqb u instance) known with
       | Some (_, value) -> value
       | None ->
           let value = compute () in
           let known =
             if entry.count >= candidate_capacity then begin
               entry.values <- Kernames.KernameMap.empty;
               entry.count <- 0;
               [] (* Do not retain the old instance list across eviction. *)
             end else known in
           entry.values <- Kernames.KernameMap.add key ((instance, value) :: known) entry.values;
           entry.count <- entry.count + 1;
           value)
  | _ -> compute ()
