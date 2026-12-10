(* Distributed under the terms of the MIT license. *)
(* Sharing of completed argument comparisons, at the
   [UntypedOpaqueConversion.argument_share] hook of the three argument
   comparers [opaque_frontend_probe], [opaque_structural_probe] and
   [opaque_argument_probe].

   This table holds POSITIVE CONVERSION ANSWERS only: an entry says that a
   completed run of a comparer on the keyed inputs returned [Some true]
   ("convertible"). A decline ([Some false] or [None]) is never stored: it
   is computed again each time. This is the one exception to the rule of
   numeral_candidate_cache.ml that no typing or conversion decision is
   cached, made on the user's ruling of 2026-11-25 and restricted to
   positive answers after the independent review of the same day. Without
   it one comparison is redone at every level of a nest of probes
   (docs/argument-comparison-sharing.md).

   Justification. Every entry is a [Some true] returned by a completed run
   of the extracted comparer on the keyed inputs. Such an answer is sound
   whenever it is returned, whatever the native tables held during the run:
   [opaque_frontend_lazy_sound], [opaque_structural_lazy_sound] and
   [opaque_argument_lazy_sound] (UntypedOpaqueCorrectness.v, with
   [RequestGuard.run_replays] for the guarded runs) conclude the
   convertibility of the two terms in the context, a fact about the keyed
   inputs that does not depend on when it is asked. Replaying it is
   therefore sound. Anything else a comparer returns is a decline, and the
   machines that consume a comparer treat it so
   ([UntypedRecursivePolicy.step_with], [TemplateLazyHead.step],
   [TemplateStructuralArguments.compare], [native_recursive_conversion]):
   they keep their own comparison for it.

   What the consumer theorems say, and what they do not. The theorems about
   these machines ([untyped_complete_with], [untyped_types_complete_with],
   [recursive_request_sound_with], [recursive_defined_with]) are stated for
   a FIXED oracle function, sound on [Some true] and defined. The shipped
   oracle is not literally that function: the extracted comparer depends on
   the state of the native tables (whnf_memo.ml, "Guarded probes": a
   weak-head answer replayed below a guarded run hides the requests of its
   tree from the guard; oracle_memo.ml: the evaluator answers as at another
   fuel), and this table adds its own replays. The shipped oracle differs
   from the Rocq function only in WHEN it answers [Some true] rather than a
   decline: it never answers [Some true] unless a completed run did. That
   the verdicts of the machines are the same under such an oracle is the
   trusted step; it is not a Rocq theorem.

   UntypedOpaqueReplay.v is not this justification. Its lemmas
   ([opaque_frontend_answer_unique], [opaque_frontend_answer_replay] and
   the four others) say that a comparer, as a Rocq partial value, has at
   most one answer and that a value returning it has the same answers.
   They hold of every Rocq function and say nothing about the extracted,
   state-dependent comparer. They are kept as sanity lemmas about the
   source hook: [argument_share] is the identity there, and the three
   comparers are their former bodies by reflexivity.

   The key, and why it is complete. In Rocq a comparer is
     opaque_X_probe declarations universes backend context left right
   and has no other argument, no section variable and no fuel: the hook
   receives every argument of its caller, and the reference closure it is
   given captures nothing else. The key has one component for each:
   - the level (which of the three comparers calls): an integer. The
     comparers are three different functions, so they never read each
     other's answers;
   - the declarations and the universe comparison: by physical identity
     ([Whnf_memo.environment]);
   - the backend ([template_split_driver]: its two flags, its selection
     function, its conversion probe, its request body and its executor,
     which carry every proposal, guard, validity test and staged
     declaration list the comparison can consult): the record, by
     physical identity. Equal records in memory have equal fields, so
     none of these closures needs an entry of its own. A backend rebuilt
     for the same arguments is another record: its comparisons are done
     again, never shared wrongly;
   - the local context: field by field ([Whnf_memo.context]: binder name
     and relevance by value, type and body by physical identity). The
     comparers take one context; the two-context requests they send are
     built below them from these inputs;
   - the two terms: by physical identity, in order (the comparison is not
     assumed symmetric).
   Trusted, as for whnf_memo.ml: a key match implies Rocq equality of
   these seven inputs. The term hashes only select a bucket.

   Staging. A staged request body ([TemplateStaged.staged_split_step])
   answers the signatures of pending inductives itself. It reaches a
   comparer only as the [template_split_body] field of its backend
   ([staged_split_backend]), so the backend component already separates
   one staging from another and from the reference body. In addition the
   key holds the staging tag of [Whnf_memo.with_graph] in force when the
   comparison starts (it is part of [Whnf_memo.environment]). Under the
   invariant (b) of whnf_memo.ml no run is forced inside the extent of
   that tag, so it is always absent here; were the invariant broken, the
   entries of two extents would stay apart instead of being mixed.

   Guards. A comparer is not a request tree: it is a partial value, and
   its guarded runs ([RequestGuard.run] in [opaque_positive_probe]) are
   runs it starts itself, each with the guard
   [opaque_request_allowed declarations], a function of the declarations
   alone. A guard in force around the caller acts on the caller's
   requests and is not an input of the comparer: it cannot forbid a
   request made inside the comparison. So there is no guard state to put
   in the key, and an answer computed while the caller is guarded is the
   answer computed while it is not (argument_memo_tests.ml runs the
   extracted guard on both sides).

   Which answers are stored: [Some true] only, when the forced value
   returns it. A decline is not stored, so the table cannot turn a
   comparison that would succeed now into a replayed decline: a comparer
   whose first run declines and whose second run succeeds (the state
   dependence above) gives the second answer the second time, as it does
   without the table. The table can only return [Some true] earlier than
   the comparer would, where a run with the same key already returned it. A
   comparison that ends by an exception stores nothing. Measured before
   the restriction: of the hits, all 4199 on sine, all 565 on
   [Complex.exp_zero], 2575 of 2578 on the fixture oracle_arith and 50,087
   of 50,146 on an omega reproducer were [Some true], and [None] was never
   stored; so declines brought almost no sharing.

   Execution. The hook wraps the [value] field of the partial value the
   reference builds; nothing is computed or looked up until that field is
   forced, and it is forced by the extracted code only: the guard
   continuation of [UntypedRecursivePolicy.step_with] (through
   [TemplateLazyHead.run] and [arguments_only]), the structural walk of
   [TemplateStructuralArguments.compare], and
   [native_recursive_conversion]. There is no continuation to resume and
   no interpreter between the lookup and the store: an entry records that
   the reference returned [Some true] in this very call. A value never
   forced stores nothing.

   Scope. The table belongs to the declaration scope of
   [Whnf_memo.with_scope]: it is dropped when that scope ends, also by an
   exception, it is empty in the next one, and nothing is shared outside
   a scope. It is bounded: reaching [capacity] entries clears it.

   Check mode. With ROCQ4ALL_WHNF_MEMO_CHECK set ([Whnf_memo.check]), a
   hit is not replayed: the reference runs again, its answer is returned,
   and it must be [Some true] as the stored one. A difference is reported
   on stderr and ends the process with exit code 4. In check mode the
   weak-head table does not replay either, but the evaluator table
   (oracle_memo.ml) still does, so the extracted comparer is not the Rocq
   function in that mode either. Check mode validates the key on the
   inputs it is run on (a second run with the same key answers [Some true]
   again); it does not validate the trusted step above.

   With ROCQ4ALL_ARGUMENT_MEMO_STATS set (same convention), the counters
   are printed on stderr when the process ends; run_tests.sh uses them to
   check that its inputs do reach this table. *)

let default_capacity = 1_048_576
let capacity = ref default_capacity
let requests = ref 0 and hits = ref 0 and stores = ref 0 and clears = ref 0
let checked = ref 0
let stats () = !requests, !hits, !stores, !clears

let mismatch = ref (fun () ->
  prerr_endline "ARGUMENT MEMO MISMATCH: a shared argument comparison differs from its recomputation";
  exit 4)

let () =
  match Sys.getenv_opt "ROCQ4ALL_ARGUMENT_MEMO_STATS" with
  | None | Some "" | Some "0" -> ()
  | Some _ -> at_exit (fun () -> Printf.eprintf
      "ARGUMENT MEMO requests=%d hits=%d checked=%d stores=%d clears=%d\n"
      !requests !hits !checked !stores !clears)

module Key = struct
  (* level, environment, backend, context, left, right *)
  type t = int * int * Obj.t * int * Ast.term * Ast.term
  let equal (l, e, b, c, t, u) (l', e', b', c', t', u') =
    t == t' && u == u' && c = c' && b == b' && e = e' && l = l'
  let hash (l, e, _, c, t, u) =
    Syntax_sharing.hash t lxor (Syntax_sharing.hash u * 31) lxor (c * 7919)
    lxor (e * 104729) lxor (l * 1299709)
end
module Answers = Hashtbl.Make (Key)

(* The table of one declaration scope, named by the scope record. A key is
   present exactly when a completed run returned [Some true] for it. *)
type table = { owner : Whnf_memo.scope; answers : unit Answers.t }
let current : table option ref = ref None
let () = Whnf_memo.on_scope_end (fun () -> current := None)

let table scope = match !current with
  | Some known when known.owner == scope -> known
  | _ ->
      let fresh = { owner = scope; answers = Answers.create 1024 } in
      current := Some fresh; fresh

let remember known key =
  if Answers.length known.answers >= !capacity then begin
    Answers.reset known.answers; incr clears
  end;
  Answers.replace known.answers key (); incr stores

let share (level : int) declarations universes backend (gamma : Ast.Env.context)
    (left : Ast.term) (right : Ast.term)
    (reference : unit -> bool option Partial.partial) : bool option Partial.partial =
  let comparison = reference () in
  { comparison with Partial.value = (fun ready ->
      match !Whnf_memo.active with
      | None -> comparison.Partial.value ready
      | Some scope ->
          incr requests;
          let known = table scope in
          let key = (level,
                     Whnf_memo.environment scope (Obj.repr declarations) (Obj.repr universes),
                     Obj.repr backend, Whnf_memo.context scope gamma, left, right) in
          if Answers.mem known.answers key then begin
            incr hits;
            if !Whnf_memo.check then begin
              incr checked;
              let fresh = comparison.Partial.value ready in
              if fresh <> Some true then !mismatch ();
              fresh
            end else Some true
          end else begin
            let answer = comparison.Partial.value ready in
            (* Only a positive answer is stored. The scope may have ended, or
               another one begun, inside the comparison. *)
            (match answer, !Whnf_memo.active, !current with
             | Some true, Some now, Some held when now == scope && held == known ->
                 remember known key
             | _ -> ());
            answer
          end) }
