(* Distributed under the terms of the MIT license. *)
(* Replay tables of the native weak head evaluator
   (OracleWhnfEvaluator.v, TemplateNatOracleProposal.v).

   Three hooks, each an identity in Rocq:
   - [registration]: the registration of the arithmetic operations is a
     partial computation that depends only on the declarations, the universe
     comparison, the two validity tests and the two inductive names. Trusted:
     the validity tests in force are determined by the declarations and the
     universe comparison, which are compared by physical identity; the
     inductive names are compared by value. The last result is kept.
   - [with_rule]: announces the rule in force (inductive and flags) for the
     evaluator calls made inside it, as [Whnf_memo.with_graph] does for
     staged bodies.
   - [share]: replays a completed answer [Some w] of the evaluator for the
     same declarations, universe comparison, rule, context and term.
     Trusted: key equality as in whnf_memo.ml, and that the evaluator is
     monotone in its fuel, so that a replayed answer is the answer at every
     fuel at which the evaluator answers. At a fuel where the evaluator
     would run out, the replay still answers; that answer is one the
     evaluator gives at a larger fuel, and it is covered by
     [evaluator_sound], which holds at every fuel.
   Evaluator entries live in their own table: they are never read by
   [Whnf_memo.share] and reference answers are never read here. *)

(* Counters, for measurements only. A comparison is declined when the
   evaluator does not bring both sides to literals. *)
let requests = ref 0 and hits = ref 0 and registrations = ref 0
let comparisons = ref 0 and declined = ref 0
let registration_seconds = ref 0. and comparison_seconds = ref 0.
let stats () = !requests, !hits, !registrations

let last_registration : (Obj.t * Obj.t * Obj.t * Obj.t * Obj.t) option ref = ref None

let registration declarations universes ind boolean (p : 'a Partial.partial) : 'a Partial.partial =
  { p with Partial.value = (fun ready ->
      match !last_registration with
      | Some (d, u, i, b, flags)
        when d == Obj.repr declarations && u == Obj.repr universes
             && i = Obj.repr ind && b = Obj.repr boolean -> Obj.obj flags
      | _ ->
          let started = Unix.gettimeofday () in
          let flags = p.Partial.value ready in
          registration_seconds := !registration_seconds +. Unix.gettimeofday () -. started;
          incr registrations;
          last_registration := Some (Obj.repr declarations, Obj.repr universes,
                                     Obj.repr ind, Obj.repr boolean, Obj.repr flags);
          flags) }

let rule : Obj.t option ref = ref None
let with_rule ind flags run =
  let outer = !rule in
  rule := Some (Obj.repr (ind, flags));
  incr comparisons;
  let started = Unix.gettimeofday () in
  let result = Fun.protect ~finally:(fun () -> rule := outer;
    comparison_seconds := !comparison_seconds +. Unix.gettimeofday () -. started) run in
  if Obj.is_int (Obj.repr result) then incr declined;
  result

module Request = struct
  type t = int * int * Ast.term
  let equal (e, c, t) (e', c', t') = t == t' && c = c' && e = e'
  let hash (e, c, t) = Syntax_sharing.hash t lxor (c * 7919) lxor (e * 104729)
end
module Requests = Hashtbl.Make (Request)

(* The table belongs to one scope of whnf_memo.ml and one rule. *)
let table : (Whnf_memo.scope * Obj.t * Ast.term Requests.t) option ref = ref None
let capacity = ref 1_048_576

let answers scope tag = match !table with
  | Some (s, r, t) when s == scope && r = tag -> t
  | _ -> let t = Requests.create 4096 in table := Some (scope, tag, t); t

let share declarations universes (gamma : Ast.Env.context) (term : Ast.term)
    (reference : unit -> Ast.term option) : Ast.term option =
  match !Whnf_memo.active, !rule with
  | Some scope, Some tag when Whnf_memo.reducible term ->
      incr requests;
      let answers = answers scope tag in
      let key = (Whnf_memo.environment scope (Obj.repr declarations) (Obj.repr universes),
                 Whnf_memo.context scope gamma, term) in
      (match Requests.find_opt answers key with
       | Some answer -> incr hits; Some answer
       | None ->
           let result = reference () in
           (match result, !Whnf_memo.active with
            | Some answer, Some current when current == scope ->
                if Requests.length answers >= !capacity then Requests.reset answers;
                Requests.replace answers key answer
            | _ -> ());
           result)
  | _ -> reference ()
