(* Sharing tests for ln_comparison_memo.ml; no kernel run is involved. *)
let check b = if not b then failwith "ln comparison sharing"
let rec nat n = if n = 0 then Datatypes.O else Datatypes.S (nat (n - 1))
let raw n = Ast.cached_Rocq_tRel (nat n)
let zero = raw 0 and one = raw 1 and two = raw 2
let name = {BasicAst.binder_name=BasicAst.Rocq_nAnon; binder_relevance=BasicAst.Relevant}
let decl ty = {TemplateBasicAst.decl_name=name; decl_body=None; decl_type=ty}
let a = decl zero and b = decl one and c = decl two
let fuel = ref 0 and env = ref 0 and uni = ref 0 and unf = ref 0 and vs = ref 0 and vi = ref 0
let guard = ref 0
let recall ?(guard=guard) ?(fuel=fuel) ?(env=env) locals l r =
  Ln_comparison_memo.recall guard fuel env uni unf vs vi locals l r
let record ?(fuel=fuel) ?(env=env) locals l r answer =
  Ln_comparison_memo.record guard fuel env uni unf vs vi locals l r answer
let yes = Some true and no = Some false
let scoped run = Syntax_sharing.with_scope (fun () -> Whnf_memo.with_scope run)
let () =
  (* Outside a declaration scope nothing is stored or replayed. *)
  check (record [a] zero one yes = yes); check (not (recall [a] zero one));
  check (let r, h, s, _ = Ln_comparison_memo.stats () in r = 0 && h = 0 && s = 0);
  (* Without syntax summaries, even closed terms keep the complete context. *)
  Whnf_memo.with_scope (fun () ->
    check (record [a] zero zero yes = yes);
    check (recall [a] zero zero);
    check (not (recall [b] zero zero)));
  scoped (fun () ->
    (* [record] returns its answer; only [Some true] is stored. *)
    check (record [a] two one no = no); check (not (recall [a] two one));
    check (record [a] two one None = None); check (not (recall [a] two one));
    check (record [a] two one yes = yes); check (recall [a] two one);
    (* The order of the terms, the fuel and the environment are part of the key. *)
    check (not (recall [a] one two));
    check (not (recall ~fuel:(ref 0) [a] two one));
    check (not (recall ~guard:(ref 0) [a] two one));
    check (not (recall ~env:(ref 0) [a] two one));
    (* [raw 2] has summary 3: it can mention the two outermost declarations.
       Contexts that agree on them match, whatever is inside. *)
    check (record [c; a; b] two zero yes = yes);
    check (recall [c; a; b] two zero);
    check (recall [a; b] two zero);
    check (recall [b; b; a; b] two zero);
    check (not (recall [c; b; b] two zero));
    check (not (recall [c; b; a] two zero));
    (* A context shorter than the cover is compared whole. *)
    check (not (recall [b] two zero));
    check (record [b] two zero yes = yes); check (recall [b] two zero);
    check (not (recall [a] two zero) || recall [a] two one);
    (* [raw 0] has summary 1 and mentions no declaration. *)
    check (record [a] zero zero yes = yes);
    check (recall [] zero zero); check (recall [c; b] zero zero);
    (* The table is bounded. *)
    let before = let _, _, _, c = Ln_comparison_memo.stats () in c in
    Ln_comparison_memo.capacity := 2;
    check (record [] one one yes = yes);
    check (let _, _, _, c = Ln_comparison_memo.stats () in c = before + 1);
    check (not (recall [a] zero zero)); check (recall [] one one);
    Ln_comparison_memo.capacity := Ln_comparison_memo.default_capacity);
  (* A new scope starts empty. *)
  scoped (fun () -> check (not (recall [] one one)));
  (* Check mode replays nothing and verifies a stored key. *)
  scoped (fun () ->
    check (record [] one one yes = yes);
    Whnf_memo.check := true;
    check (not (recall [] one one));
    check (record [] one one yes = yes);
    let failed = ref false in
    Ln_comparison_memo.mismatch := (fun () -> failed := true);
    check (record [] one one no = no); check !failed;
    Whnf_memo.check := false);
  print_endline "ln_comparison_memo_tests: PASS"
