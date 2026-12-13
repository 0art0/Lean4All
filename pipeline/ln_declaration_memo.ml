(* Distributed under the terms of the MIT license. *)

(* The Rocq hooks call the reference thunk. A hit replays a completed result
   for the same request. Keys retain all inputs, including the complete local
   context, and use physical equality for terms and executable policies.
   Whnf_memo assigns exact identities to contexts and includes the active
   staged environment in the global identity. The two arithmetic runners
   share a table: their closing hint is valid and does not change the result
   (run_short_sorted_cumul_hinted_exact). LNReplayPolicy proves the extracted
   key, table and replay rules.
   LNReplayInstances relates completed answers to these reference operations.
   Physical identities and the pre-existing scoped context identifiers are
   interpreted by the native runtime. *)

let enabled = Sys.getenv_opt "ROCQ4ALL_LN_DECL_MEMO" <> Some "0"
let stats = match Sys.getenv_opt "ROCQ4ALL_LN_DECL_MEMO_STATS" with
  | None | Some "" | Some "0" -> false
  | Some _ -> true

module Key = struct
  type t = (Whnf_memo.scope, int, Obj.t, Datatypes.nat, Ast.term) Ln_replay_policy.request
  let equal : t -> t -> bool = Ln_replay_policy.matches ( == ) ( = ) ( == ) ( = ) ( == )

  let hash (key : t) =
    let other_hash = match key.other with
      | None -> 0
      | Some term -> Syntax_sharing.hash term
    in
    Syntax_sharing.hash key.subject lxor (other_hash * 31) lxor
    (key.context * 7919) lxor (key.environment * 104729)
end

module Make (Result : sig
  type t
  val name : string
  val keep : t -> bool
  val equal : t -> t -> bool
end) = struct
  module Answers = Hashtbl.Make (Key)
  let capacity = 65_536
  let answers : Result.t Answers.t = Answers.create 256
  let requests = ref 0 and hits = ref 0 and stores = ref 0 and verified = ref 0
  let () =
    Whnf_memo.on_scope_end (fun () ->
      if Answers.length answers <> 0 then Answers.reset answers);
    if stats then at_exit (fun () ->
      Printf.eprintf "LN DECL MEMO %s requests=%d hits=%d stores=%d verified=%d\n"
        Result.name !requests !hits !stores !verified)

  let share ?opening declarations universes locals options subject other reference =
    { Partial.defined = Util.hTrue;
      value = fun proof ->
        let run () = (reference ()).Partial.value proof in
        match !Whnf_memo.active with
        | None -> run ()
        | Some scope ->
            if stats then incr requests;
            let key = {
              Ln_replay_policy.owner = scope;
              environment = Whnf_memo.environment scope
                (Obj.repr declarations) (Obj.repr universes);
              context = Whnf_memo.context scope locals;
              options; subject; other;
              opening = (match opening with
                | None -> None
                | Some (size, depth, closed) ->
                    Some ((size, depth), Stdlib.Option.map (Whnf_memo.context scope) closed))
            } in
            let owner_matches () = match !Whnf_memo.active with
              | Some current -> current == scope | None -> false in
            let store = Ln_replay_policy.retain owner_matches
              (fun () -> Ln_replay_policy.at_capacity capacity (Answers.length answers)) Result.keep
              (fun () -> Answers.clear answers)
              (fun actual () -> Answers.replace answers key actual; if stats then incr stores) in
            let check known actual () =
              if not (Result.equal known actual) then begin
                Printf.eprintf "LN DECL MEMO MISMATCH: %s\n" Result.name;
                exit 4
              end;
              if stats then incr verified in
            Ln_replay_policy.replay (Answers.find_opt answers key) !Whnf_memo.check
              run store (fun () -> if stats then incr hits) check (fun answer () -> answer) () }
end

module Exposure = Make (struct
  type t = Ast.term
  let name = "exposure"
  let keep _ = true
  let equal a b = Whnf_memo.same_answer (Some a) (Some b)
end)

module Cumul = Make (struct
  type t = bool option
  let name = "cumulativity"
  let keep answer = answer = Some true
  let equal = ( = )
end)

module Inference = Make (struct
  type t = Ast.term option
  let name = "inference"
  let keep = function Some _ -> true | None -> false
  let equal = Whnf_memo.same_answer
end)

let exposure declarations universes unfolds locals relevance subject reference =
  if enabled && (Whnf_memo.reducible subject ||
    match subject with Ast.Rocq_tVar _ -> true | _ -> false)
  then Exposure.share declarations universes locals
    [Obj.repr unfolds; Obj.repr relevance] subject None reference
  else reference ()

let cumulative guard fuel declarations universes unfolds valid_sort valid_instance locals lhs rhs reference =
  if enabled && lhs != rhs then
    Cumul.share declarations universes locals
      [Obj.repr guard; Obj.repr fuel; Obj.repr unfolds; Obj.repr valid_sort; Obj.repr valid_instance]
      lhs (Some rhs) reference
  else reference ()

let inference declarations universes policy valid_sort valid_instance guard
    (size : Datatypes.nat) (depth : Datatypes.nat) raw carried locals
    (closed : Ast.Env.context option) reference =
  if enabled && (match raw with
    | Ast.Rocq_tRel _ | Ast.Rocq_tSort _ | Ast.Rocq_tNat _ -> false
    | _ -> true)
  then
    Inference.share ~opening:(size, depth, closed) declarations universes locals
      [Obj.repr policy; Obj.repr valid_sort; Obj.repr valid_instance; Obj.repr guard]
      raw carried reference
  else reference ()
