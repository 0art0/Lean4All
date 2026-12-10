(* Distributed under the terms of the MIT license. *)
(* Replay tables of the native weak head evaluator
   (OracleWhnfEvaluator.v, TemplateNatOracleProposal.v).

   Three hooks, each an identity in Rocq:
   - [registration]: the registration of the arithmetic operations is a
     partial computation of the declarations, the universe comparison, the
     two validity tests, the staged view and the two inductive names. The
     key of the cache is smaller: the declarations and the universe
     comparison, compared by physical identity, and the two inductive
     names, compared by value. The validity tests and the staged view are
     not in the key. Trusted, as an invariant of the call sites: the only
     chain of calls that reaches this hook ([direct_global_declaration],
     then [arithmetic_worker_driver], then [oracle_run]) builds the
     universe comparison and the two validity tests together, from the
     same prepared levels, so that the same universe comparison (the same
     record in memory) never comes with other validity tests. A caller
     that paired one universe comparison with two different validity
     tests would break this. The universe comparison is a fresh record for
     each checked declaration, so in effect the cache holds the
     registration of one declaration: it is computed once per checked
     declaration that asks for it, not once per environment. Only the last
     result is kept. The shortcut producer can compute Nat-only flags
     before Bool is available, so the key also identifies its producer.
   - [with_rule]: announces the rule in force (inductive and flags) for the
     evaluator calls made inside it, as [Whnf_memo.with_graph] does for
     staged bodies.
   - [share]: replays a completed answer [Some w] of the evaluator for the
     same declarations, universe comparison, rule, context and term.
     Trusted: key equality as in whnf_memo.ml. The fuel is not in the key
     and an answer [None] is never stored, so a stored answer is replayed
     at other fuels than the one it was computed at; this is routine. The
     evaluator is NOT claimed to be monotone in its fuel, and it is not:
     close to exhaustion the evaluation of an argument answers [None], the
     rule then declines and the answer is the stuck application, whereas a
     larger fuel answers a literal. What soundness rests on is weaker:
     every stored answer is an answer of the evaluator at SOME fuel for the
     same key. [evaluator_sound] holds at every fuel, and [rule_sound]
     quantifies over any sound [eval], so the function that replays stored
     answers is still [eval_sound]. The extracted evaluator therefore
     differs from the Rocq function only by answering, on some requests, as
     the Rocq function does at another fuel.
   Evaluator entries live in their own table: they are never read by
   [Whnf_memo.share] and reference answers are never read here.

   Check mode. With ROCQ4ALL_WHNF_MEMO_CHECK set ([Whnf_memo.check]), the
   first hit of each stored answer runs the evaluator again (nested
   requests are replayed as usual) and compares its answer with the stored
   one by [TemplateSyntaxEquality.eqb_template_term]; the first
   [registration_checks] hits of the registration cache run the
   registration again and compare the flags. A difference is reported on
   stderr and ends the process with exit code 4, as in whnf_memo.ml. A
   recomputation that answers [None] is not a difference: it is the
   evaluator running out at the fuel of the hit. Since the evaluator is not
   monotone in its fuel (above), two answers [Some] could in principle
   differ for that reason alone; this is reported too, and has not been
   observed at the fuel in use.

   With ROCQ4ALL_ORACLE_MEMO_STATS set (same convention), the counters are
   printed on stderr when the process ends; run_tests.sh uses them to check
   that its arithmetic inputs do reach the evaluator. *)

(* Counters, for measurements only. A comparison is declined when the
   evaluator does not bring both sides to literals. *)
let requests = ref 0 and hits = ref 0 and registrations = ref 0
let comparisons = ref 0 and declined = ref 0
let registration_seconds = ref 0. and comparison_seconds = ref 0.
let stats () = !requests, !hits, !registrations

(* Check mode (header). *)
let registration_checks = 64
let registration_checked = ref 0 and checked = ref 0 and exhausted = ref 0
let mismatch reason =
  prerr_endline ("ORACLE MEMO MISMATCH: " ^ reason);
  exit 4
let () =
  match Sys.getenv_opt "ROCQ4ALL_ORACLE_MEMO_STATS" with
  | None | Some "" | Some "0" -> ()
  | Some _ -> at_exit (fun () -> Printf.eprintf
      "ORACLE MEMO requests=%d hits=%d checked=%d exhausted=%d registrations=%d registration_checked=%d comparisons=%d declined=%d\n"
      !requests !hits !checked !exhausted !registrations !registration_checked !comparisons !declined)

let last_registration : (bool * Obj.t * Obj.t * Obj.t * Obj.t * Obj.t) option ref = ref None

let registration ?(shortcut = false) declarations universes ind boolean (p : 'a Partial.partial) : 'a Partial.partial =
  { p with Partial.value = (fun ready ->
      match !last_registration with
      | Some (producer, d, u, i, b, flags)
        when producer = shortcut && d == Obj.repr declarations && u == Obj.repr universes
             && i = Obj.repr ind && b = Obj.repr boolean ->
          if !Whnf_memo.check && !registration_checked < registration_checks then begin
            incr registration_checked;
            if Obj.repr (p.Partial.value ready) <> flags then
              mismatch "the replayed registration differs from its recomputation"
          end;
          Obj.obj flags
      | _ ->
          let started = Unix.gettimeofday () in
          let flags = p.Partial.value ready in
          registration_seconds := !registration_seconds +. Unix.gettimeofday () -. started;
          incr registrations;
          last_registration := Some (shortcut, Obj.repr declarations, Obj.repr universes,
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
(* An entry is the answer and whether check mode has compared it. *)
let table : (Whnf_memo.scope * Obj.t * (Ast.term * bool ref) Requests.t) option ref = ref None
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
       | Some (answer, compared) ->
           incr hits;
           if !Whnf_memo.check && not !compared then begin
             compared := true; incr checked;
             match reference () with
             | Some fresh ->
                 if not (fresh == answer || TemplateSyntaxEquality.eqb_template_term fresh answer) then
                   mismatch "a replayed answer of the evaluator differs from its recomputation"
             | None -> incr exhausted
           end;
           Some answer
       | None ->
           let result = reference () in
           (match result, !Whnf_memo.active with
            | Some answer, Some current when current == scope ->
                if Requests.length answers >= !capacity then Requests.reset answers;
                Requests.replace answers key (answer, ref false)
            | _ -> ());
           result)
  | _ -> reference ()
