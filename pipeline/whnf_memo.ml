(* Distributed under the terms of the MIT license. *)
(* Replay of completed reference answers to weak-head requests, at the
   [TemplatePartial.whnf_share] hook of [TemplatePartial.step].

   Source justification (TemplateConversionWhnfReplay.v): the answer of the
   reference graph to a weak-head request is unique, and a step that returns
   an answer of the graph has the same executions as the step itself. These
   lemmas speak of one fixed body. What makes an entry of this table one of
   their answers is an invariant of the execution, which is trusted and
   stated below.

   Trusted here, as for the other exact reference-result tables:
   - a key match implies Rocq equality of the four inputs: the declarations
     and the universe comparison by physical identity, the local context
     field by field (binder name and relevance by value, type and body by
     physical identity), the term by physical identity;
   - the request body in force is the reference one for these inputs, or the
     staged one of [TemplateStaged.staged_split_step], which answers the
     signatures of pending inductives itself: that body announces its staged
     declarations through [with_graph], and their physical identity is part
     of the key, so answers never cross from one staging to another or to the
     reference body;
   - the interpreter invariant: whoever resumes the continuation of a request
     of a tree built by [share] passes it an answer that the graph of the
     body in force gives to that request. An entry is written when the
     continuation placed after the reference tree is resumed, with the value
     this tree returned; under the invariant that value is the answer of the
     reference graph for the key.
   The term hash only selects a bucket. No answer is assumed for an open
   request, nothing is replayed outside a declaration scope, and the table
   dies with its scope.

   Who resumes continuations in the extracted checker, and why each keeps the
   invariant:
   - [PFix.orec_inst], the fixpoint of [computational_pfix]: it answers a
     request with the result of the run of the same step on that request;
   - the interpreter of whnf_evidence.ml: it answers a request with its own
     run of the same body on that request, or with the result of an earlier
     such run for the same context and term;
   - [template_split_import] and [untyped_split_import]: they rename the
     requests of a tree and pass every answer unchanged to its continuation;
   - [Untyped.step] answers an imported request with a run of the template
     body of its backend, and for a selected one with the value of
     [template_split_execute]; both have the reference graph for every
     backend of the checker (see the proposals below);
   - [RequestGuard.lift] resumes a continuation only with the value of a
     guarded run that succeeded, which is an answer of the unguarded graph by
     [RequestGuard.run_replays]; when the guarded run declines it drops the
     continuation, and nothing is stored.
   A new interpreter or tree transformer must guarantee the same: it resumes
   a continuation only with an answer of the graph of the body in force for
   the request of that node, as often as it likes, or not at all. One that
   feeds made up, default or approximated answers, or answers of another
   body, would fill this table with values the lemmas do not cover; it must
   run outside a declaration scope or under a body announced like the staged
   one.

   Certified proposals. The bodies of the natural number backends
   (TemplateNatContextStage.v, TemplateNatBooleanBackend.v,
   TemplateNatWorkerBackend.v, TemplateNatArithmeticBackend.v,
   TemplateNatBooleanCheckedNumeral.v) answer selected requests by a
   proposal ([CertifiedShortcut.shortcut_body]). Their graph is the reference
   one by [CertifiedShortcut.shortcut_run_reference], under the soundness
   and totality of the proposal, which are proved for a well formed
   environment under the open assumptions. Neither the identity of the
   proposal nor the [valid_sort] and [valid_instance] parameters it reads
   are part of the key, on purpose: a sound proposal returns reference
   answers whatever these are, so a weak-head answer computed while a
   proposal answered some nested request is the reference answer, and it is
   replayed to reference runs of the same declaration. The price is the
   blast radius of a proposal that would be unsound: without this table its
   wrong answer reaches the runs that select it; with it, every weak-head
   answer computed above it in the same declaration is stored and reaches
   the later requests with the same key, also in runs that never consult the
   proposal.

   Guarded probes: a known difference with the Rocq function. A replayed
   answer is the tree [o_ret answer], with none of the requests of the
   reference tree. [RequestGuard.lift] declines when a request below it is
   forbidden, so the Rocq guarded run of a weak-head request declines if its
   execution meets a forbidden request, where the extracted one succeeds
   with the reference answer when the table holds it (the last test of
   whnf_memo_tests.ml shows it with the extracted guard). The outcome of a
   probe ([UntypedOpaqueConversion.opaque_positive_probe]) therefore depends
   on what the table holds. This is not covered by
   TemplateConversionWhnfReplay.v, whose lemmas compare bodies and not
   guarded trees. What remains true: a probe is a positive proposal, of
   which only the answer true is used; a guarded run that succeeds returns
   the answer of the unguarded graph, with or without the table, and the
   retained unguarded comparison decides every probe that does not answer
   true. So the table can only make a probe succeed more often, with a true
   answer, and verdicts are those of the reference checker. Building guarded trees with the table bypassed
   restores the Rocq behaviour and was measured: nearly all weak-head
   requests of the heavy declarations are below the probe, and the bypass
   costs a factor 2 to 6.5 on them, so it is not done.

   Dynamic extent of the staging tag. [with_graph] covers the synchronous
   construction of the first node of a staged step, and [share] reads the
   tag while it builds its key. This is right as long as (a) every call of
   the hook for a staged body happens inside that extent, and (b) nothing
   inside it forces a run of another body. Today the hook is called only by
   [TemplatePartial.step], itself only by [TemplateSplit.step], whose first
   node is built at once; the continuations of a tree call [k answer] and
   never the step, except [CertifiedShortcut.shortcut_body], which calls the
   reference step from a guard continuation, and there the marker is inside
   that step. Nested runs are forced only inside continuations and the
   [value] closures of partial values. A step that would force a nested run
   while it builds its tree, or a hook called from a continuation outside
   the marker, would break (a) or (b).

   Check mode. With ROCQ4ALL_WHNF_MEMO_CHECK set (to anything but the empty
   string or 0), a hit is not replayed: the reference tree runs again, and
   when it returns its answer is compared with the stored one by
   [TemplateSyntaxEquality.eqb_template_term]. A difference is reported on
   stderr and ends the process with exit code 4. Runs in check mode cost
   what runs without the table cost. *)

let default_capacity = 1_048_576
let capacity = ref default_capacity
let requests = ref 0 and hits = ref 0 and stores = ref 0 and clears = ref 0
let stats () = !requests, !hits, !stores, !clears

let check = ref (match Sys.getenv_opt "ROCQ4ALL_WHNF_MEMO_CHECK" with
  | None | Some "" | Some "0" -> false
  | Some _ -> true)
let mismatch = ref (fun () ->
  prerr_endline "WHNF MEMO MISMATCH: a replayed weak-head answer differs from its recomputation";
  exit 4)
let same_answer (a : Ast.term option) (b : Ast.term option) = match a, b with
  | None, None -> true
  | Some x, Some y -> x == y || TemplateSyntaxEquality.eqb_template_term x y
  | _ -> false

module Declaration = struct
  type t = int * Ast.term TemplateBasicAst.context_decl
  let names a b = a.BasicAst.binder_relevance = b.BasicAst.binder_relevance &&
    match a.BasicAst.binder_name, b.BasicAst.binder_name with
    | BasicAst.Rocq_nAnon, BasicAst.Rocq_nAnon -> true
    | BasicAst.Rocq_nNamed x, BasicAst.Rocq_nNamed y -> Byte_string.eqb x y
    | _ -> false
  let equal (i, x) (j, y) = i = j && (x == y ||
    (x.TemplateBasicAst.decl_type == y.TemplateBasicAst.decl_type &&
     (match x.TemplateBasicAst.decl_body, y.TemplateBasicAst.decl_body with
      | None, None -> true | Some t, Some u -> t == u | _ -> false) &&
     names x.TemplateBasicAst.decl_name y.TemplateBasicAst.decl_name))
  let hash (i, x) =
    (i * 1000003) lxor (Syntax_sharing.hash x.TemplateBasicAst.decl_type * 31) lxor
    (match x.TemplateBasicAst.decl_body with None -> 17 | Some t -> Syntax_sharing.hash t)
end
module Declarations = Hashtbl.Make (Declaration)

module Request = struct
  type t = int * int * Ast.term
  let equal (e, c, t) (e', c', t') = t == t' && c = c' && e = e'
  let hash (e, c, t) = Syntax_sharing.hash t lxor (c * 7919) lxor (e * 104729)
end
module Requests = Hashtbl.Make (Request)

type scope = {
  mutable environments : (Obj.t * Obj.t * Obj.t option * int) list;
  contexts : int Declarations.t;
  mutable next_context : int;
  front : (Ast.Env.context * int) array;
  mutable front_position : int;
  answers : Ast.term option Requests.t;
}

let active : scope option ref = ref None
let front_size = 64
let new_scope () = {
  environments = []; contexts = Declarations.create 1024; next_context = 0;
  front = Array.make front_size ([], 0); front_position = 0;
  answers = Requests.create 4096 }

(* One table per checked declaration. A nested scope is the enclosing one. *)
(* The scope of this table is also the scope of the table of argument
   comparisons (argument_memo.ml), which reads [active], [environment] and
   [context] and is dropped through [scope_end]. That table holds conversion
   answers and has its own justification in its header. *)
(* [scope_end] runs when the scope ends, also by an exception: the tables
   that live in the same scope (argument_memo.ml) are dropped there. *)
let scope_end : (unit -> unit) ref = ref (fun () -> ())
let on_scope_end cleanup =
  let previous = !scope_end in
  scope_end := Ln_replay_policy.chain cleanup previous

let with_scope run = match !active with
  | Some _ -> run ()
  | None ->
      active := Some (new_scope ());
      Fun.protect ~finally:(fun () -> active := None; !scope_end ()) run

(* The staged declarations of the request body in force, if it is a staged
   one. The step of a request is computed synchronously inside [with_graph],
   and [share] reads the staging while it builds its key. *)
let staging : Obj.t option ref = ref None
let with_graph staged run =
  let outer = !staging in
  staging := Some (Obj.repr staged);
  Fun.protect ~finally:(fun () -> staging := outer) run

let same_staging a b = match a, b with
  | None, None -> true | Some x, Some y -> x == y | _ -> false

let environment scope declarations universes =
  let staged = !staging in
  let rec find = function
    | (d, u, s, id) :: _ when d == declarations && u == universes && same_staging s staged -> id
    | _ :: rest -> find rest
    | [] ->
        let id = Stdlib.List.length scope.environments in
        scope.environments <- (declarations, universes, staged, id) :: scope.environments; id in
  find scope.environments

(* The identifier of a context determines every field of every declaration:
   equal identifiers come from equal tails and [Declaration.equal] heads. *)
let rec context scope (gamma : Ast.Env.context) = match gamma with
  | [] -> 0
  | head :: tail ->
      let found = ref (-1) and i = ref 0 in
      while !found < 0 && !i < front_size do
        let (known, id) = Array.unsafe_get scope.front !i in
        if known == gamma then found := id; incr i
      done;
      if !found >= 0 then !found else begin
        let key = (context scope tail, head) in
        let id = match Declarations.find_opt scope.contexts key with
          | Some id -> id
          | None ->
              scope.next_context <- scope.next_context + 1;
              Declarations.add scope.contexts key scope.next_context;
              scope.next_context in
        scope.front.(scope.front_position) <- (gamma, id);
        scope.front_position <- (scope.front_position + 1) mod front_size;
        id
      end

(* Requests whose reference step returns at once are not worth an entry. *)
let reducible = function
  | Ast.Rocq_tRel _ | Ast.Rocq_tCast _ | Ast.Rocq_tLetIn _ | Ast.Rocq_tApp _
  | Ast.Rocq_tConst _ | Ast.Rocq_tCase _ | Ast.Rocq_tProj _ -> true
  | _ -> false

let remember scope key answer =
  if Requests.length scope.answers >= !capacity then begin
    Requests.reset scope.answers; incr clears
  end;
  Requests.replace scope.answers key answer; incr stores

let share declarations universes (gamma : Ast.Env.context) (term : Ast.term)
    (reference : unit -> ('a, 'b, Ast.term option) PFix.orec) :
    ('a, 'b, Ast.term option) PFix.orec =
  match !active with
  | None -> reference ()
  | Some scope ->
      if not (reducible term) then reference () else begin
        incr requests;
        let key = (environment scope (Obj.repr declarations) (Obj.repr universes),
                   context scope gamma, term) in
        match Requests.find_opt scope.answers key with
        | Some answer when !check ->
            incr hits;
            PFix.orec_bind (reference ()) (fun fresh ->
              if not (same_answer answer fresh) then !mismatch ();
              PFix.Rocq_o_ret fresh)
        | Some answer -> incr hits; PFix.Rocq_o_ret answer
        | None ->
            PFix.orec_bind (reference ()) (fun answer ->
              (* The scope may have ended, or another one begun, before the
                 enclosing interpreter resumes this continuation. *)
              (match !active with
               | Some current when current == scope -> remember scope key answer
               | _ -> ());
              PFix.Rocq_o_ret answer)
      end
