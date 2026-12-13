(* Distributed under the terms of the MIT license. *)

(* The scope is a single partially applied argument comparator. Declarations,
   universes, evaluator closures and both mode flags are captured by that
   comparator. Never move a table across comparators. A hit reuses the
   completed Boolean computation at exactly the same remaining fuel, context
   and ordered pair, including failed probes. *)
module Key = struct
  type t = Datatypes.nat * Ast.Env.context * Ast.term * Ast.term
  let equal (n, ctx, t, u) (m, other, x, y) =
    n == m && t == x && u == y && Context_evidence.Context.equal ctx other
  let hash (_, _, t, u) = Syntax_sharing.hash t * 31 + Syntax_sharing.hash u
end
module Table = Hashtbl.Make (Key)
type cache = bool Table.t

let with_arguments run = run (Table.create 32)

let share cache fuel ctx left right run =
  let key = fuel, ctx, left, right in
  match Table.find_opt cache key with
  | Some answer ->
      if !Whnf_memo.check && run () <> answer then
        failwith "LN argument comparison replay mismatch";
      answer
  | None ->
      let answer = run () in
      if Table.length cache < 65_536 then Table.replace cache key answer;
      answer

(* Each table belongs to one guarded evaluator closure. The closure fixes
   the rule, the folded constants, the environment and universe comparison.
   Physical identity of every input suffices even for a failed probe. *)
module Evaluations = Hashtbl.Make (struct
  type t = Datatypes.nat * Ast.Env.context * Ast.term
  let equal (n, ctx, t) (m, other, u) = n == m && ctx == other && t == u
  let hash (_, _, t) = Syntax_sharing.hash t
end)

type exact_cache = Ast.term option Evaluations.t

let share_exact cache fuel ctx term run =
  let key = fuel, ctx, term in
  match Evaluations.find_opt cache key with
  | Some answer ->
      if !Whnf_memo.check && not (Whnf_memo.same_answer (run ()) answer) then
        failwith "LN guarded evaluation replay mismatch";
      answer
  | None ->
      let answer = run () in
      if Evaluations.length cache < 65_536 then Evaluations.replace cache key answer;
      answer

(* In guarded_rule_cached the only observation of the depth parameter
   is the test for zero. Every recursive call uses its predecessor and
   passes through the same hook. The rule, including its own literal
   depth, is fixed by the closure. A completed traversal which never
   observed zero therefore has exactly the same execution at any budget
   covering its deepest call. Count every child, including failed
   alternatives and cache hits. Never reuse a traversal that saw zero.

   Use this only for the deep evaluator. The small evaluator retains
   exact keys, including its negative answers at zero. *)
module Traversals = Hashtbl.Make (struct
  type t = Ast.Env.context * Ast.term
  let equal (ctx, t) (other, u) = ctx == other && t == u
  let hash (_, t) = Syntax_sharing.hash t
end)

type traversal_cache = {
  entries : (int * Ast.term option) Traversals.t;
  mutable frame : (Datatypes.nat * int) option;
  mutable needed : int;
}

type evaluator = Exact of exact_cache | Deep of traversal_cache
type evaluation_cache = evaluator option ref

let with_evaluations run = run (ref None)

let rec depth_of n = function
  | Datatypes.O -> n
  | Datatypes.S k -> depth_of (n + 1) k

let share_traversal cache fuel ctx term run =
  let parent = cache.frame and previous = cache.needed in
  let available = match parent with
    | None -> depth_of 0 fuel
    | Some (Datatypes.S child, n) when child == fuel -> n - 1
    | Some _ -> invalid_arg "guarded evaluator did not descend by one"
  in
  let key = ctx, term in
  let observe used =
    cache.frame <- parent;
    cache.needed <- match parent with
      | None -> 0
      | Some _ -> max previous (used + 1)
  in
  let compute () =
    cache.frame <- Some (fuel, available);
    cache.needed <- 1;
    match run () with
    | answer ->
        let used = cache.needed in
        observe used;
        if used <= available then begin
          if Traversals.length cache.entries >= 524_288 then
            Traversals.clear cache.entries;
          Traversals.replace cache.entries key (used, answer)
        end;
        answer
    | exception exn ->
        cache.frame <- parent;
        cache.needed <- previous;
        raise exn
  in
  match Traversals.find_opt cache.entries key with
  | Some (used, answer) when used <= available ->
      if !Whnf_memo.check then begin
        if not (Whnf_memo.same_answer (compute ()) answer) then
          failwith "LN guarded traversal replay mismatch"
      end else observe used;
      answer
  | _ -> compute ()

let share_evaluation (cache : evaluation_cache) fuel ctx term run =
  let selected = match !cache with
    | Some selected -> selected
    | None ->
        let selected =
          if depth_of 0 fuel < 4096 then Exact (Evaluations.create 32)
          else Deep { entries = Traversals.create 32; frame = None; needed = 0 }
        in
        cache := Some selected;
        selected
  in
  match selected with
  | Exact exact -> share_exact exact fuel ctx term run
  | Deep deep -> share_traversal deep fuel ctx term run
