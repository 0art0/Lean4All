(* Replay tests for whnf_memo.ml; mock reference trees assert no kernel typing. *)
let check b = if not b then failwith "WHNF answer replay"
let raw n = Ast.cached_Rocq_tRel n
let zero = raw Datatypes.O
let one = raw (Datatypes.S Datatypes.O)
let name = {BasicAst.binder_name=BasicAst.Rocq_nAnon; binder_relevance=BasicAst.Relevant}
let declaration = {TemplateBasicAst.decl_name=name; decl_body=None; decl_type=zero}
let environment = ref 0 and universes = ref 0
let calls = ref 0
(* A reference tree that asks one nested request before returning. *)
let reference answer () = incr calls; PFix.Rocq_o_rec ((), fun () -> PFix.Rocq_o_ret answer)
let rec finish = function
  | PFix.Rocq_o_ret v -> v
  | PFix.Rocq_o_grd (_, k) -> finish (k (Obj.repr ()))
  | PFix.Rocq_o_rec (q, k) -> finish (k q)
let ask ?(env=environment) ?(uni=universes) context term answer =
  Whnf_memo.share env uni context term (reference answer)
let returned = function PFix.Rocq_o_ret _ -> true | _ -> false
(* Full and Nat-only registration can see the same environment and names. *)
let check_registration_producers () =
  let flags shortcut validators expected =
    let registration =
      Oracle_memo.registration shortcut validators environment universes "Nat" "Bool"
        (Partial.p_ret expected) in
    registration.Partial.value (Obj.repr ()) in
  let sort = Obj.repr (ref 0) and instance = Obj.repr (ref 0) in
  let validators = sort, instance in
  Stdlib.List.iter (fun shortcut ->
    ignore (flags (not shortcut) validators true);
    check (not (flags shortcut validators false));
    check (flags shortcut (Obj.repr (ref 0), instance) true);
    check (not (flags shortcut validators false));
    check (flags shortcut (sort, Obj.repr (ref 0)) true);
    check (not (flags shortcut validators false));
    Whnf_memo.with_graph (ref 0) (fun () -> check (flags shortcut validators true));
    check (not (flags shortcut validators false));
    check (flags (not shortcut) validators true)) [true; false]

let () =
  check_registration_producers ();
  (* Outside a declaration scope the hook is the reference. *)
  calls := 0;
  check (finish (ask [] one (Some zero)) = Some zero);
  check (finish (ask [] one (Some zero)) = Some zero); check (!calls = 2);
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    (* A completed answer is replayed, an unfinished tree is not. *)
    let pending = ask [declaration] one (Some zero) in
    check (not (returned pending)); check (!calls = 1);
    let again = ask [declaration] one (Some zero) in
    check (not (returned again)); check (!calls = 2);
    check (finish pending = Some zero);
    let replay = ask [declaration] one (Some one) in
    check (returned replay); check (finish replay = Some zero); check (!calls = 2);
    (* Failed completed answers are answers of the graph as well. *)
    check (finish (ask [] one None) = None);
    check (returned (ask [] one (Some zero))); check (!calls = 3);
    (* Every component of the key matters. *)
    calls := 0;
    let fields = [
      {declaration with TemplateBasicAst.decl_type=one};
      {declaration with TemplateBasicAst.decl_body=Some zero};
      {declaration with TemplateBasicAst.decl_body=Some one};
      {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_relevance=BasicAst.Irrelevant}};
      {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed (Byte_string.of_string "x")}}] in
    Stdlib.List.iter (fun d -> ignore (finish (ask [d] one (Some zero)))) fields;
    check (!calls = 5);
    ignore (finish (ask [declaration; declaration] one (Some zero))); check (!calls = 6);
    ignore (finish (ask [declaration; Stdlib.List.hd fields] one (Some zero))); check (!calls = 7);
    ignore (finish (ask ~env:(ref 0) [declaration] one (Some zero))); check (!calls = 8);
    ignore (finish (ask ~uni:(ref 0) [declaration] one (Some zero))); check (!calls = 9);
    let app = Ast.cached_Rocq_tApp zero [one] in
    let clone : Ast.term = Obj.obj (Obj.dup (Obj.repr app)) in
    ignore (finish (ask [] app (Some zero))); ignore (finish (ask [] clone (Some zero)));
    check (!calls = 11);
    (* Equal names in two native representations, and rebuilt contexts, match. *)
    let named n = {declaration with TemplateBasicAst.decl_name={name with BasicAst.binder_name=BasicAst.Rocq_nNamed n}} in
    let x = Byte_string.of_string "x" and y = Byte_string.Cons ('x', Byte_string.of_string "") in
    calls := 0;
    ignore (finish (ask [named x; declaration] one (Some zero)));
    check (returned (ask [named y; {declaration with TemplateBasicAst.decl_type=zero}] one (Some zero)));
    check (!calls = 1));
  (* A new scope starts empty; a continuation resumed after its scope stores nothing. *)
  calls := 0;
  let late = Whnf_memo.with_scope (fun () ->
    check (not (returned (ask [declaration] one (Some zero)))); ask [] one (Some zero)) in
  Whnf_memo.with_scope (fun () ->
    ignore (finish late);
    check (not (returned (ask [] one (Some zero)))); check (!calls = 3));
  (* Bounded: reaching the capacity clears the table. *)
  Whnf_memo.capacity := 2;
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let a = Ast.cached_Rocq_tApp zero [zero] and b = Ast.cached_Rocq_tApp one [zero]
    and c = Ast.cached_Rocq_tApp one [one] in
    Stdlib.List.iter (fun t -> ignore (finish (ask [] t (Some zero)))) [a; b; c];
    check (!calls = 3);
    check (returned (ask [] c (Some zero)));
    check (not (returned (ask [] a (Some zero)))); check (!calls = 4));
  Whnf_memo.capacity := Whnf_memo.default_capacity;
  (* A staged request body has its own answers: one staging never replays the
     answers of another staging or of the reference body, nor the converse. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    let first = ref 0 and second = ref 0 in
    let staged s answer = finish (Whnf_memo.with_graph s (fun () -> ask [] one answer)) in
    check (finish (ask [] one (Some zero)) = Some zero); check (!calls = 1);
    check (staged first (Some one) = Some one); check (!calls = 2);
    check (staged second None = None); check (!calls = 3);
    check (staged first (Some zero) = Some one);
    check (staged second (Some zero) = None);
    check (finish (ask [] one (Some one)) = Some zero); check (!calls = 3);
    (* The staging ends with its step, also by an exception. *)
    (try Whnf_memo.with_graph first (fun () -> failwith "step") with Failure _ -> ());
    check (finish (ask [] one (Some one)) = Some zero); check (!calls = 3);
    (* Nested stagings restore the enclosing one. *)
    Whnf_memo.with_graph first (fun () ->
      Whnf_memo.with_graph second (fun () -> ());
      check (finish (ask [] one (Some zero)) = Some one)); check (!calls = 3));
  (* A nested scope is the enclosing one: it sees and extends the same table,
     and its end, also by an exception, does not end the enclosing scope. *)
  let a = Ast.cached_Rocq_tApp zero [zero] and b = Ast.cached_Rocq_tApp one [zero] in
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    ignore (finish (ask [] a (Some zero)));
    Whnf_memo.with_scope (fun () ->
      check (returned (ask [] a (Some one)));
      ignore (finish (ask [] b (Some one))));
    check (finish (ask [] b (Some zero)) = Some one); check (!calls = 2);
    (try Whnf_memo.with_scope (fun () -> raise Exit) with Exit -> ());
    check (returned (ask [] a (Some one))); check (returned (ask [] b (Some zero)));
    check (!calls = 2));
  (* An exception ends the scope: no hook outside, and the next scope is empty. *)
  calls := 0;
  (try Whnf_memo.with_scope (fun () -> ignore (finish (ask [] a (Some zero))); raise Exit)
   with Exit -> ());
  check (not (returned (ask [] a (Some zero)))); check (!calls = 2);
  ignore (finish (ask [] a (Some zero)));
  Whnf_memo.with_scope (fun () ->
    check (not (returned (ask [] a (Some zero)))); check (!calls = 4));
  (* An interpreter that drops a continuation, as a guard does when it
     declines, leaves no entry: the next request runs its own reference. *)
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    (match ask [] a (Some zero) with
     | PFix.Rocq_o_rec ((), _) -> ()
     | _ -> check false);
    let next = ask [] a (Some one) in
    check (not (returned next)); check (finish next = Some one); check (!calls = 2);
    check (finish (ask [] a (Some zero)) = Some one); check (!calls = 2));
  (* Check mode: a hit runs the reference tree again and compares. *)
  let mismatches = ref 0 in
  let report = !Whnf_memo.mismatch in
  Whnf_memo.check := true; Whnf_memo.mismatch := (fun () -> incr mismatches);
  Whnf_memo.with_scope (fun () ->
    calls := 0;
    ignore (finish (ask [] a (Some (Ast.cached_Rocq_tApp zero [one]))));
    let same = ask [] a (Some (Ast.cached_Rocq_tApp zero [one])) in
    check (not (returned same)); check (!calls = 2);
    check (finish same = Some (Ast.cached_Rocq_tApp zero [one])); check (!mismatches = 0);
    check (finish (ask [] a (Some one)) = Some one); check (!mismatches = 1);
    check (finish (ask [] a None) = None); check (!mismatches = 2);
    ignore (finish (ask [] b None)); ignore (finish (ask [] b None)); check (!mismatches = 2);
    (* A dropped check continuation reports nothing. *)
    ignore (ask [] a (Some one)); check (!mismatches = 2));
  Whnf_memo.check := false; Whnf_memo.mismatch := report;
  (* The extracted guard, and the documented difference with the Rocq
     function. The body asks the forbidden request 1 inside the weak-head
     request 0. A guarded step of 0 exposes that request and declines at it,
     and stores nothing. Once an unguarded run has stored the answer of 0,
     the same guarded step no longer sees request 1 and succeeds, with the
     reference answer; the Rocq guarded run declines in both cases. *)
  let module Guard = TemplateConversionRequestGuard.RequestGuard in
  Whnf_memo.with_scope (fun () ->
    let body q =
      if q = 0 then Whnf_memo.share environment universes [] a
        (fun () -> PFix.Rocq_o_rec (1, fun answer -> PFix.Rocq_o_ret answer))
      else PFix.Rocq_o_ret (Some zero) in
    let rec plain tree = match tree with
      | PFix.Rocq_o_ret v -> v
      | PFix.Rocq_o_grd (_, k) -> plain (k (Obj.repr ()))
      | PFix.Rocq_o_rec (q, k) -> plain (k (plain (body q))) in
    let allowed q = q <> 1 in
    let rec probe tree = match tree with
      | PFix.Rocq_o_ret v -> v
      | PFix.Rocq_o_grd (_, k) -> probe (k (Obj.repr ()))
      | PFix.Rocq_o_rec (q, k) -> probe (k (probe (Guard.step body allowed q))) in
    check (probe (Guard.step body allowed 0) = None);
    check (not (returned (body 0)));
    check (plain (body 0) = Some zero);
    check (returned (body 0));
    check (probe (Guard.step body allowed 0) = Some (Some zero));
    (* In check mode the reference tree runs again, and the guard declines. *)
    Whnf_memo.check := true;
    check (probe (Guard.step body allowed 0) = None);
    Whnf_memo.check := false);
  print_endline "whnf memo tests: ok"
