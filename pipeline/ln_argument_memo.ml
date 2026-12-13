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

type evaluation_cache = Ast.term option Evaluations.t

let with_evaluations run = run (Evaluations.create 32)

let share_evaluation cache fuel ctx term run =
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
