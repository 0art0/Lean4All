(* Run against the same native worker as the checker. *)
open Fast_constant.Main

let test_interning () =
  (* Force a full hash collision between two different node constructors. *)
  let i = node_hash (Rel 0) lxor node_hash (FVar 0) in
  let a = mk (Rel i) and b = mk (FVar 0) in
  assert (a.h = b.h && a != b);
  let initial = Array.length !hc in
  let terms = Array.init (4 * initial) (fun j -> mk (Rel j)) in
  assert (Array.length !hc > initial);
  assert (mk (Rel i) == a && mk (FVar 0) == b);
  Array.iteri (fun j t -> assert (mk (Rel j) == t)) terms;
  let app = mk_app b [|a|] in
  assert (mk_app b [|a|] == app);
  assert (mk_app b [|b|] != app)

let test_substitution () =
  (* The same open subterm occurs both outside and under a binder. *)
  let head = mk (FVar 0) and arg = mk (FVar 1) in
  let apply x = mk_app head [|x|] in
  let shared = apply (mk (Rel 1)) in
  let prod a b = mk (Prod (BasicAst.Relevant, a, b)) in
  let body = prod shared shared in
  let expected x = prod (apply (mk (Rel 0))) (apply x) in
  assert (inst [|arg|] body == expected arg);
  assert (inst [|head|] body == expected head)

let test_instance_translation () =
  let open Datatypes in
  let open Ast in
  let open Universes in
  let var = Universe.of_level (Level.Rocq_lvar O) in
  let zero = Universe.zero and one = Universe.plus (S O) Universe.zero in
  let domain = cached_Rocq_tSort (Sort.Rocq_sType var) in
  let binder = { BasicAst.binder_name = BasicAst.Rocq_nAnon;
                 binder_relevance = BasicAst.Relevant } in
  let kn = Kernames.MPfile [], Byte_string.of_string "Poly" in
  let ind = { Kernames.inductive_mind = kn; inductive_ind = O } in
  let arg = cached_Rocq_tInd ind [var] in
  let shared = cached_Rocq_tApp (cached_Rocq_tConst kn [var])
    [arg; cached_Rocq_tConstruct ind O [var]; cached_Rocq_tRel O] in
  let body = cached_Rocq_tLambda binder domain
    (cached_Rocq_tLetIn binder shared domain shared) in
  let ty = cached_Rocq_tProd binder domain body in
  let compare_instance u =
    let result = tr_constant u ty in
    assert (result == tr (subst_instance_constr u ty));
    result
  in
  assert (tr_constant [] ty == tr ty);
  let first = compare_instance [zero] in
  assert (first != compare_instance [one]);
  assert (first == compare_instance [zero]);
  assert (Hashtbl.length instance_terms = 2);
  (* Cast handling must still obey the active inference mode. *)
  let cast = cached_Rocq_tCast shared BasicAst.Cast domain in
  let saved = !Fast_constant.strict_inference in
  Fun.protect ~finally:(fun () -> Fast_constant.strict_inference := saved) (fun () ->
    Fast_constant.strict_inference := false;
    (match tr_constant [zero] cast with
     | exception Fast_constant.Unknown "cast" -> ()
     | _ -> assert false);
    Fast_constant.strict_inference := true;
    assert (tr_constant [zero] cast == tr (subst_instance_constr [zero] cast)))

let test_binders () =
  let open BasicAst in
  let typ = mk (Sort (Universes.Sort.Rocq_sType Universes.Universe.zero)) in
  let rel n = mk (Rel n) in
  let lam ty body = mk (Lam (Relevant, ty, body)) in
  let prod ty body = mk (Prod (Relevant, ty, body)) in
  (* An explicit empty local context exercises one-at-a-time opening.
     Clear the memo so both paths must infer the term independently. *)
  let compare_inference t expected =
    let run ctx =
      Term_ids.reset infer_cache;
      try Ok (infer_in ctx t) with Fast_constant.Reject msg -> Error msg
    in
    let a = run None and b = run (Some []) in
    match a, b, expected with
    | Ok x, Ok y, Ok z -> assert (x == y && y == z)
    | Error m, Error n, Error reason -> assert (m = n && n = reason)
    | _ -> assert false
  in
  let strict = !Fast_constant.strict_inference and valid = !cur_vs in
  Fun.protect ~finally:(fun () ->
    Fast_constant.strict_inference := strict;
    cur_vs := valid) (fun () ->
    Fast_constant.strict_inference := true;
    cur_vs := (fun _ -> true);
    (* fun (A : Type) (x : A) (B : Type) (y : B) => x or y *)
    let binders make body = make typ (make (rel 0) (make typ (make (rel 0) body))) in
    compare_inference (binders lam (rel 2)) (Ok (binders prod (rel 3)));
    compare_inference (binders lam (rel 0)) (Ok (binders prod (rel 1)));
    let ty = binders prod (rel 3) in
    let expected = infer_in (Some []) ty in
    compare_inference ty (Ok expected);
    compare_inference (binders lam (rel 4)) (Error "loose bvar");
    compare_inference (binders prod (rel 4)) (Error "loose bvar");
    compare_inference (lam typ (mk (Lam (Irrelevant, rel 0, rel 0))))
      (Error "lambda relevance");
    compare_inference (prod typ (mk (Prod (Irrelevant, rel 0, rel 0))))
      (Error "prod relevance"))

let test_inductive_traversals () =
  let open Datatypes in
  let open Ast in
  let name s = Kernames.MPfile [], Byte_string.of_string s in
  let kn = name "Block" and other = name "Other" in
  let ind = cached_Rocq_tInd
    { Kernames.inductive_mind = kn; inductive_ind = O } [] in
  let binder = { BasicAst.binder_name = BasicAst.Rocq_nAnon;
                 binder_relevance = BasicAst.Relevant } in
  let prod a b = cached_Rocq_tProd binder a b in
  let rel = cached_Rocq_tRel O in
  (* The domain and codomain share a node but have different binder depths. *)
  let name_block = TemplateIndCheck.name_inductive_block kn (S O) O [] in
  let abstract = PCUICToTemplate.abstract_inductive_block kn (S O) O [] in
  assert (name_block (prod rel rel) == prod ind rel);
  assert (abstract (prod ind ind) == prod rel (cached_Rocq_tRel (S O)));
  assert (abstract (name_block (prod rel rel)) == prod rel rel);
  let fn = cached_Rocq_tConst other [] in
  let rec dag n x =
    if n = 0 then x else dag (n - 1) (cached_Rocq_tApp fn [x; x]) in
  let tree = dag 25 ind in
  assert (PCUICToTemplateOccurrence.template_no_ind_occ other tree);
  assert (not (PCUICToTemplateOccurrence.template_no_ind_occ kn tree));
  assert (abstract tree == dag 25 rel);
  assert (name_block (dag 25 rel) == tree);
  let calls = ref 0 in
  let lookup _ = incr calls; S O in
  assert (DefinitionHeights.term_dependency_height lookup tree = S O);
  assert (!calls = 1);
  assert (DefinitionHeights.term_dependency_height (fun _ -> O) tree = O)

let test_wide_stamps () =
  let open BinNums in
  let rec shift n x = if n = 0 then x else shift (n - 1) (Rocq_xO x) in
  let a = shift Sys.int_size Rocq_xH and b = shift Sys.int_size (Rocq_xI Rocq_xH) in
  assert (Fast_annotation.stamp_hash a = Fast_annotation.stamp_hash b);
  let module Table = Fast_annotation.Annotations in
  let cache = Table.create 4 in
  Table.add cache (a,a) 1;
  Table.add cache (a,b) 2;
  Table.add cache (b,a) 3;
  assert (Table.find cache (a,a) = 1 && Table.find cache (a,b) = 2);
  assert (Table.find cache (b,a) = 3 && not (Table.mem cache (b,b)))

let test_local_expansion () =
  let open Ast in
  let open Datatypes in
  let open LeanTranslate in
  let binder = { BasicAst.binder_name = BasicAst.Rocq_nAnon;
                 binder_relevance = BasicAst.Relevant } in
  let sort = cached_Rocq_tSort (Universes.Sort.Rocq_sType Universes.Universe.zero) in
  let rec nat i = if i = 0 then O else S (nat (i-1)) in
  let variable i = cached_Rocq_tRel (nat i) in
  let lambda = cached_Rocq_tLambda binder sort in
  let apply f x = mkApps f [x] in
  let assume = Env.vass binder sort and define t = Env.vdef binder t sort in
  let head = variable 0 and tail = variable 1 in
  let body = apply head tail in
  let contexts = [
    []; [assume]; [define sort]; [define (lambda head)];
    [define head; define sort]; [assume; define body; assume; assume];
    [define (lambda tail); define (apply head head); define head; assume];
    [define body; assume; define body; define sort; assume];
    [define body; assume; define body; define head; assume]
  ] in
  let check ctx k t =
    let reference = unfold_local_definitions_reference ctx k t in
    assert (unfold_local_definitions ctx k t = reference)
  in
  with_expansion (fun () ->
    Stdlib.List.iter (fun ctx ->
      for i = 0 to 6 do
        let v = variable i in
        let shared = apply v body in
        Stdlib.List.iter (check ctx O)
          [v; shared; lambda shared; lambda (lambda shared);
           cached_Rocq_tLetIn binder v sort shared;
           apply shared (lambda shared)];
        check ctx (S O) shared
      done) contexts);
  (* An exception must restore the enclosing expansion scope. *)
  (try with_expansion (fun () -> raise Exit) with Exit -> ());
  check [define sort] O head

let test_annotation () =
  let open Ast in
  let open Datatypes in
  let cache = Fast_annotation.create () in
  let binder = { BasicAst.binder_name = BasicAst.Rocq_nAnon;
                 binder_relevance = BasicAst.Relevant } in
  let t = cached_Rocq_tRel O and u = cached_Rocq_tRel (S O) in
  let plain = cached_Rocq_tApp t [u] in
  let encoded = cached_Rocq_tVar (Byte_string.of_string "projection") in
  ignore (Fast_annotation.key cache [] t);
  assert (not (Lazy.is_val cache.contexts));
  assert (Fast_annotation.unchanged cache plain);
  assert (not (Fast_annotation.unchanged cache (cached_Rocq_tApp encoded [u])));
  assert (not (Fast_annotation.unchanged cache (cached_Rocq_tApp plain [t])));
  assert (not (Fast_annotation.unchanged cache (cached_Rocq_tLambda binder u t)));
  let ctx = [Env.vass binder u] in
  let key = Fast_annotation.key cache ctx t in
  Fast_annotation.add cache key plain;
  let get ctx = Fast_annotation.find cache (Fast_annotation.key cache ctx t) in
  assert (get [Env.vass binder u] = Some plain);
  assert (get [Env.vass binder t] = None);
  assert (get [Env.vdef binder t u] = None);
  assert (get (Env.vass binder u :: ctx) = None);
  assert (Fast_annotation.find (Fast_annotation.create ()) key = None);
  (* Slot 0 depends through its local value on slot 2. Changing slot 1
     is harmless, while changing slot 2 must invalidate the entry. *)
  let sort = cached_Rocq_tSort (Universes.Sort.Rocq_sType Universes.Universe.zero) in
  let a = Env.vass binder sort and b = Env.vdef binder sort sort in
  let dependent = Env.vdef binder u sort in
  let subject = cached_Rocq_tLambda binder sort u in
  let id ctx = fst (Fast_annotation.key cache ctx subject) in
  let selected = id [dependent; a; a] in
  assert (selected < 0);
  assert (selected = id [dependent; b; a]);
  assert (selected <> id [dependent; a; b]);
  assert (selected <> id [Env.vdef binder t sort; a; a]);
  assert (id [dependent; a] > 0);
  assert (id [a; a] = id [a; b]);
  let wide = cached_Rocq_tRel (Fast_constant.nat_of_int (Sys.int_size + 1)) in
  assert (fst (Fast_annotation.key cache [a] wide) > 0)

let test_translation () =
  let open LeanQuotient in
  let open LeanTranslate in
  let calls = ref 0 in
  let program _ = incr calls; PFix.Rocq_o_ret (IOk ()) in
  let run = Fast_translation.share_requests program in
  let expr = XNat (Byte_string.of_string "12") in
  let request = CTranslate (st_init, [], expr) in
  ignore (run request);
  ignore (run request);
  assert (!calls = 1);
  let another = { st_init with st_decls = st_init.st_decls } in
  ignore (run (CTranslate (another, [], expr)));
  assert (!calls = 2);
  ignore (Fast_translation.share_requests program request);
  assert (!calls = 3);
  let fail _ = incr calls; PFix.Rocq_o_ret (IReject Byte_string.empty) in
  let reject = Fast_translation.share_requests fail in
  ignore (reject request);
  ignore (reject request);
  assert (!calls = 5);
  (* Equal term hashes alone cannot distinguish the operation, the
     projection index, the universe assignment or the local context. *)
  let open Datatypes in
  let g = st_init.st_globals in
  let t = Ast.cached_Rocq_tRel O in
  let binder = { BasicAst.binder_name = BasicAst.Rocq_nAnon;
                 binder_relevance = BasicAst.Relevant } in
  let once req =
    let before = !calls in
    ignore (run req);
    ignore (run req);
    assert (!calls = before + 1)
  in
  once (CTranslate (st_init, [([], Universes.Sort.Rocq_sSProp)], expr));
  once (CInfer (g, [], t));
  once (CInfer (g, [Ast.Env.vass binder t], t));
  once (CAnnotate (g, [], t));
  once (CWhnf (g, t));
  once (CProject (g, [], O, t));
  once (CProject (g, [], S O, t));
  Stdlib.List.iter (fun req ->
    let before = !calls in
    ignore (run req);
    ignore (run req);
    assert (!calls = before + 2))
    [CImport (st_init, []); CEnsure (st_init, [], BinNums.N0)]

let test_translation_names () =
  let name () = [LeanQuotient.NStr (Byte_string.of_string "same")] in
  let a = name () and b = name () in
  let calls = ref 0 in
  let lookup n = Fast_names.share n (fun () ->
    incr calls; Kernames.MPfile [], LeanQuotient.render_name n) in
  assert (a != b);
  let ordinary n = LeanTranslate.kn_shared n BinNums.N0 in
  let recursor n = LeanTranslate.kn_rec_shared n BinNums.N0 in
  let expected = ordinary a and expected_rec = recursor a in
  Fast_names.with_scope (fun () ->
    let key = lookup a in
    assert (lookup a == key && !calls = 1);
    assert (lookup b == key && !calls = 1);
    (* Distinguish numeric and string components, component boundaries and
       equal prefixes. Sharing also works for freshly rebuilt names. *)
    let str s = LeanQuotient.NStr (Byte_string.of_string s) in
    let num = LeanQuotient.NNum BinNums.N0 in
    let render n = Byte_string.to_string (LeanQuotient.render_name n) in
    Stdlib.List.iter (fun n ->
      assert (Byte_string.to_string (snd (lookup n)) = render n))
      [[num]; [str "0"]; [str "x.y"]; [str "x"; str "y"];
       [str "x"; num]; [str "x"; str "0"]];
    let cached = ordinary a and cached_rec = recursor b in
    assert (cached = expected && cached_rec = expected_rec && cached <> cached_rec);
    assert (cached == ordinary b && cached_rec == recursor a);
    assert (cached <> LeanTranslate.kn_shared a (BinNums.Npos BinNums.Rocq_xH));
    let before = !calls in
    for _ = 1 to 1000 do
      assert (lookup (name ()) == key);
      ignore (lookup [str "x"; num])
    done;
    assert (!calls = before);
    (try Fast_names.with_scope (fun () -> ignore (lookup a); raise Exit)
     with Exit -> ());
    assert (lookup a == key && !calls = before + 1));
  assert (!Fast_names.current = None)

let test_weak_slots () =
  (* Force the probe limit, then verify sharing in the overflow table. *)
  let make i = Ast.Rocq_tVar (17, 0, Byte_string.of_string (string_of_int i)) in
  let live = Array.init 64 (fun i -> Ast.cached_intern_exact (make i)) in
  Gc.full_major ();
  Array.iteri (fun i t ->
    assert (Ast.cached_intern_exact (make i) == t);
    if i > 0 then assert (t != live.(i-1))) live;
  let weak = Weak.create 1 in
  let save () =
    let t = Ast.cached_Rocq_tVar (Byte_string.of_string "weak-slot-only") in
    Weak.set weak 0 (Some t) in
  save ();
  Gc.full_major (); Gc.full_major ();
  assert (not (Weak.check weak 0))

let test_application_spines () =
  let open LeanTranslate in
  let open LeanQuotient in
  let number i = NatLit.to_N (Z.of_int i) in
  let stamp i = BinNat.N.succ_pos (number i) in
  let atom i = XBVar (number i), SkLeaf (stamp i) in
  let apply i (f,kf) (x,kx) = XApp (f,x), SkApp (stamp i,kf,kx) in
  (* The right argument is visited first. The left one then demands a
     prefix that the right argument has already translated. *)
  let prefix = apply 10 (atom 1) (atom 2) in
  let full = apply 12 (apply 11 prefix (atom 3)) (atom 4) in
  let expr,shape = apply 14 (apply 13 (atom 5) prefix) full in
  let calls = ref [] in
  let run reject computation =
    let answer req = match req with
      | CTranslate (st,[],XBVar i) ->
          calls := i :: !calls;
          if reject && i = number 3 then IReject Byte_string.empty
          else
            let t = Ast.cached_Rocq_tRel (BinNat.N.to_nat i) in
            let t = if i = number 1 then app t [t] else t in
            IOk (Obj.repr (t,st))
      | _ -> failwith "unexpected translation request" in
    calls := [];
    let rec eval = function
      | PFix.Rocq_o_ret r -> r
      | PFix.Rocq_o_grd (_,k) -> eval (k (Obj.repr ()))
      | PFix.Rocq_o_rec (req,k) -> eval (k (answer req))
    in
    let result = eval computation in
    result, Stdlib.List.rev !calls in
  let reference () = mbind (tmemo st_init [] StampMemo.empty expr shape)
    (fun (((term,_),st),_) -> mret (term,st)) in
  let fast () = translate_annotated_sk st_init [] expr shape in
  (match run false (reference ()), run false (fast ()) with
   | (IOk (a,_),x), (IOk (b,_),y) ->
       assert (a == b && x = y && x = Stdlib.List.map number [4;3;2;1;5])
   | _ -> assert false);
  match run true (reference ()), run true (fast ()) with
  | (IReject _,x), (IReject _,y) -> assert (x = y && x = Stdlib.List.map number [4;3])
  | _ -> assert false

let test_abbreviation () =
  (* The second argument is discarded. Comparing it before unfolding can
     recurse through unrelated instances, as in Polynomial.Bivariate.swap. *)
  let open Datatypes in
  let module E = Fast_constant.E in
  let r = BasicAst.Relevant in
  let binder = { BasicAst.binder_name = BasicAst.Rocq_nAnon;
                 binder_relevance = r } in
  let ty = Ast.cached_Rocq_tSort (Universes.Sort.Rocq_sType Universes.Universe.zero) in
  let lam = Ast.cached_Rocq_tLambda binder ty in
  let prod = Ast.cached_Rocq_tProd binder ty in
  let kn = Kernames.MPfile [], Byte_string.of_string "keepFirst" in
  let cb = { E.cst_type = prod (prod ty);
             cst_body = Some (lam (lam (Ast.cached_Rocq_tRel (S O))));
             cst_universes = Universes.Monomorphic_ctx;
             cst_relevance = r; cst_quot = None; cst_height = O;
             cst_abbrev = true; cst_opaque = false } in
  let field = Kernames.MPfile [], Byte_string.of_string "field" in
  let ind = { Kernames.inductive_mind = kn; inductive_ind = O } in
  let projection = { Kernames.proj_ind = ind; proj_npars = O; proj_arg = O } in
  let body = lam (Ast.cached_Rocq_tProj projection (Ast.cached_Rocq_tRel O)) in
  let field_cb = { cb with E.cst_body = Some body } in
  load_env [kn,E.ConstantDecl cb; field,E.ConstantDecl field_cb];
  Fun.protect ~finally:(fun () -> load_env []) (fun () ->
    let f = mk (Const (kn_id kn, [])) in
    let app a b = mk_app f [|a; b|] in
    let variable () = new_tfvar r (tr ty) None in
    let x = variable () and y = variable () and z = variable () in
    (* Check the scheduling of projections with extra arguments. *)
    let reduce = prefer_projection_reduction (kn_id field) in
    assert (reduce [|x|] [|y|]);
    assert (reduce [|x; y|] [|x; z|]);
    assert (reduce [|x; app x y|] [|y; app x z|]);
    assert (not (reduce [|x; app x y|] [|x; app x z|]));
    let before = !n_deq in
    assert (deq (app x y) (app x z));
    assert (!n_deq = before + 1);
    assert (not (deq (app y x) (app z x))))

let () =
  with_decl_caches test_abbreviation;
  test_translation_names ();
  test_weak_slots ();
  test_application_spines ();
  with_decl_caches test_binders;
  test_wide_stamps ();
  test_local_expansion ();
  test_annotation ();
  test_translation ();
  test_inductive_traversals ();
  let before = with_decl_caches (fun () ->
    test_interning ();
    test_substitution ();
    test_instance_translation ();
    let t = mk (Rel 0) in
    Term_ids.add whnf_cache t.id t;
    Term_ids.add whnf_core_cache t.id t;
    Term_ids.add infer_cache t.id t;
    t)
  in
  assert (!hc_size = 0 && !hc == initial_slots);
  assert (Array.for_all (fun slot -> slot == empty_slot) initial_slots);
  assert (Subst_keys.length inst_memo = 0);
  assert (Hashtbl.length instance_terms = 0);
  Stdlib.List.iter (fun table -> assert (Term_ids.length table = 0))
    [whnf_cache; whnf_core_cache; infer_cache];
  with_decl_caches (fun () -> assert (mk (Rel 0) != before));
  (* An exception must also clear the small table without any growth. *)
  (try with_decl_caches (fun () -> test_instance_translation (); raise Exit)
   with Exit -> ());
  assert (Hashtbl.length instance_terms = 0);
  assert (!hc_size = 0 && Array.for_all (fun slot -> slot == empty_slot) !hc);
  print_endline "Fast checker cache tests passed"
