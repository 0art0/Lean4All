(* Distributed under the terms of the MIT license. *)
(* Policy of the native caches: never cache a typing or conversion decision.
   The values of this file are observations of
   arithmetic_size_candidate_reference, constrained by a proof at the Rocq
   call site. The declaration list, names, instances and numerals are immutable.

   One exception to the policy exists, by the user's ruling of 2026-11-25,
   restricted after the independent review of the same day: argument_memo.ml
   shares, within one declaration and no further, the POSITIVE answers of
   the three argument comparers of UntypedOpaqueConversion.v
   ([opaque_frontend_probe], [opaque_structural_probe],
   [opaque_argument_probe]). What is cached is only "a completed run of the
   comparer on these inputs returned [Some true]". Nothing else is covered:
   no decline ([Some false] or [None]), no inferred type, no verdict of a
   declaration, no answer of [untyped_conv] or of any other request, nothing
   across declarations. The justification is in the header of
   argument_memo.ml: every input of the comparer is a key component; a
   [Some true] is sound whenever a run returns it
   ([opaque_frontend_lazy_sound], [opaque_structural_lazy_sound],
   [opaque_argument_lazy_sound] in UntypedOpaqueCorrectness.v), which is a
   fact about the keyed inputs; consumers treat anything else as a decline.
   The uniqueness lemmas of UntypedOpaqueReplay.v are sanity lemmas about
   the source hook, true of every Rocq function, and are not this
   justification. The consumer theorems ([untyped_complete_with],
   [recursive_request_sound_with], [recursive_defined_with]) are stated for
   a fixed oracle function; the shipped oracle differs from the Rocq
   function only in when it answers [Some true] rather than a decline. *)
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
