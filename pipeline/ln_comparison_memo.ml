(* Distributed under the terms of the MIT license. *)
(* Sharing of completed comparisons of the locally nameless kernel, at the
   hooks [TemplateLNNatShortcut.comparison_recall] and
   [TemplateLNNatShortcut.comparison_record] of [hinted_kernel_step], the
   request step of the runner the [--ln] checker executes.

   This table holds POSITIVE CONVERSION ANSWERS only, as argument_memo.ml
   does for the reference checker: an entry says that a completed run of the
   kernel step on a comparison request returned [Some true]. Any other
   answer is never stored and is computed again each time. It was added on
   the user's ruling of 2026-12-05. Without it the kernel compares the same
   two terms again at every level of a nest of binders: on
   [Real.lt._proof_1] of Mathlib the two instance paths to [Semiring Rat]
   are compared several hundred thousand times and the declaration does not
   finish, where the reference checker takes 0.06 s.

   What is trusted. In Rocq [comparison_recall] is [false] and
   [comparison_record] returns its answer, so the Rocq runner never replays
   anything and [run_short_sorted_cumul_hinted_exact] is a reflexivity
   proof. The shipped runner differs from it: where a key is present it
   answers [Some true] at once, with the memo state unchanged, instead of
   running the request. Two claims justify that and neither is a Rocq
   theorem.

   1. Replay. A [Some true] returned by a completed run of the kernel step
      on a request is the answer of that request, a fact about the request
      that does not depend on when it is asked. Returning it again for the
      same request is what the Rocq runner would compute. The memo state it
      would also have updated (exposure entries, closed context) only caches
      facts that are recomputed on demand.

   2. Context independence. The key does not hold the whole local context.
      Local variables are named from the outside ([K.name_index]: the newest
      of [size] declarations is named [size]), so a term whose cached
      summary (the exact least cutoff from which it has no free index, read
      through [Syntax_sharing.supported]) is [s] mentions at most the [s - 1] outermost
      declarations. The key holds those declarations only. The claim is
      that a [Some true] answer for two terms does not depend on the
      declarations they cannot mention: the same terms under two contexts
      that agree on the covered declarations are convertible in both or in
      neither. The kernel names the binders it opens after the context
      length, so the two runs differ by a renaming of fresh names; the claim
      includes that this renaming does not change a positive answer. When a
      summary is unknown or not canonical, or exceeds the context, the key
      holds the whole context and only claim 1 is used.

   Measured on the slice of [Real.lt._proof_1] (5510 declarations): with the
   whole context in the key 15% of the comparisons are replayed and the
   declaration still does not finish; with the covered declarations 56% are
   and it takes a few seconds. Replaying under any context at all, without
   the cover, is wrong and was observed to reject [Nat.ble_eq_true_of_le].

   The key. The hooks receive every argument of the request step and the
   request:
   - the declarations and the universe comparison: by physical identity
     ([Whnf_memo.environment], which also holds the staging in force);
   - the fuel, the unfolding predicate and the two validity tests: by
     physical identity;
   - the covered declarations of the local context, field by field
     ([Whnf_memo.context]: binder name and relevance by value, type and
     body by physical identity);
   - the two terms: by physical identity, in order.
   Trusted, as for argument_memo.ml: a key match implies Rocq equality of
   these inputs. The term hashes only select a bucket.

   Which answers are stored: [Some true] only, by [comparison_record], which
   the runner calls with the answer of a completed request. The table can
   only make the runner answer [Some true] earlier than it would.

   Scope. The table belongs to the declaration scope of
   [Whnf_memo.with_scope]: it is named by the scope record, a new scope
   starts from an empty table, and outside a scope nothing is stored or
   replayed. It is bounded: reaching [capacity] entries clears it.

   Check mode. With ROCQ4ALL_WHNF_MEMO_CHECK set ([Whnf_memo.check]) nothing
   is replayed: every request runs, and when its key is present its answer
   must be [Some true] again. A difference is reported on stderr and ends
   the process with exit code 4. This validates both claims on the inputs it
   is run on.

   With ROCQ4ALL_LN_COMPARISON_MEMO_STATS set, the counters are printed on
   stderr when the process ends. *)

let default_capacity = 1_048_576
let capacity = ref default_capacity
let requests = ref 0 and hits = ref 0 and stores = ref 0 and clears = ref 0
let checked = ref 0
let stats () = !requests, !hits, !stores, !clears

let mismatch = ref (fun () ->
  prerr_endline "LN COMPARISON MEMO MISMATCH: a shared comparison differs from its recomputation";
  exit 4)

let () =
  match Sys.getenv_opt "ROCQ4ALL_LN_COMPARISON_MEMO_STATS" with
  | None | Some "" | Some "0" -> ()
  | Some _ -> at_exit (fun () -> Printf.eprintf
      "LN COMPARISON MEMO requests=%d hits=%d checked=%d stores=%d clears=%d\n"
      !requests !hits !checked !stores !clears)

module Key = struct
  (* environment, fuel, unfolds, valid_sort, valid_instance, covered context,
     left, right *)
  type t = int * Obj.t * Obj.t * Obj.t * Obj.t * int * Ast.term * Ast.term
  let equal (e, f, u, s, i, c, l, r) (e', f', u', s', i', c', l', r') =
    l == l' && r == r' && c = c' && e = e' && f == f' && u == u' && s == s' && i == i'
  let hash (e, _, _, _, _, c, l, r) =
    Syntax_sharing.hash l lxor (Syntax_sharing.hash r * 31) lxor (c * 7919) lxor (e * 104729)
end
module Answers = Hashtbl.Make (Key)

type table = { owner : Whnf_memo.scope; answers : unit Answers.t }
let current : table option ref = ref None

let table scope = match !current with
  | Some known when known.owner == scope -> known
  | _ ->
      let fresh = { owner = scope; answers = Answers.create 1024 } in
      current := Some fresh; fresh

let rec drop n context =
  if n <= 0 then context else match context with [] -> [] | _ :: rest -> drop (n - 1) rest

(* [closed_at k term]: the term is known to have no free index from [k] on.
   [Syntax_sharing.supported] is replaced by cache_term_hashes with a read
   of the summary cached in the term, which is exact when it answers; an
   unknown or not canonical summary answers [false] here. Before that
   replacement, or outside a sharing scope, the answer is [false] and the
   key holds the whole context. *)
let rec nat n = if n <= 0 then Datatypes.O else Datatypes.S (nat (n - 1))
let closed_at k (term : Ast.term) = match !Syntax_sharing.active with
  | None -> false
  | Some state -> Syntax_sharing.supported state (nat k) term (fun () -> false)

(* The least [s <= bound] with [closed_at s], knowing [closed_at bound]. *)
let cutoff bound term =
  let rec search low high =
    (* not closed at low - 1 (or low = 0), closed at high *)
    if low >= high then high
    else let middle = (low + high) / 2 in
      if closed_at middle term then search low middle else search (middle + 1) high in
  search 0 bound

(* The declarations the two terms can mention: the outermost [s - 1], where
   [s] is the larger cutoff. The context lists the newest declaration
   first. *)
let covered (locals : Ast.Env.context) (left : Ast.term) (right : Ast.term) =
  let size = Stdlib.List.length locals in
  if size = 0 || not (closed_at (size + 1) left && closed_at (size + 1) right) then locals
  else
    let wanted =
      Stdlib.max 0 (Stdlib.max (cutoff (size + 1) left) (cutoff (size + 1) right) - 1) in
    if wanted >= size then locals else drop (size - wanted) locals

let key scope fuel declarations universes unfolds valid_sort valid_instance locals left right =
  (Whnf_memo.environment scope (Obj.repr declarations) (Obj.repr universes),
   Obj.repr fuel, Obj.repr unfolds, Obj.repr valid_sort, Obj.repr valid_instance,
   Whnf_memo.context scope (covered locals left right), left, right)

let recall fuel declarations universes unfolds valid_sort valid_instance
    (locals : Ast.Env.context) (left : Ast.term) (right : Ast.term) : bool =
  match !Whnf_memo.active with
  | None -> false
  | Some scope ->
      incr requests;
      if !Whnf_memo.check then false
      else begin
        let known = table scope in
        let found = Answers.mem known.answers
          (key scope fuel declarations universes unfolds valid_sort valid_instance locals left right) in
        if found then incr hits;
        found
      end

let record fuel declarations universes unfolds valid_sort valid_instance
    (locals : Ast.Env.context) (left : Ast.term) (right : Ast.term)
    (answer : bool option) : bool option =
  (match !Whnf_memo.active with
   | None -> ()
   | Some scope ->
       let known = table scope in
       let entry = key scope fuel declarations universes unfolds valid_sort valid_instance
         locals left right in
       if Answers.mem known.answers entry then begin
         if !Whnf_memo.check then begin
           incr hits; incr checked;
           if answer <> Some true then !mismatch ()
         end
       end else if answer = Some true then begin
         if Answers.length known.answers >= !capacity then begin
           Answers.reset known.answers; incr clears
         end;
         Answers.replace known.answers entry (); incr stores
       end);
  answer
