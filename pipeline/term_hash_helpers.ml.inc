(* Distributed under the terms of the MIT license. *)
(* Inserted after Ast.term; every child already carries exact metadata. *)
let cached_hash = function
| Rocq_tRel(h,s,_) -> h
| Rocq_tVar(h,s,_) -> h
| Rocq_tEvar(h,s,_,_) -> h
| Rocq_tSort(h,s,_) -> h
| Rocq_tCast(h,s,_,_,_) -> h
| Rocq_tProd(h,s,_,_,_) -> h
| Rocq_tLambda(h,s,_,_,_) -> h
| Rocq_tLetIn(h,s,_,_,_,_) -> h
| Rocq_tApp(h,s,_,_) -> h
| Rocq_tConst(h,s,_,_) -> h
| Rocq_tInd(h,s,_,_) -> h
| Rocq_tConstruct(h,s,_,_,_) -> h
| Rocq_tCase(h,s,_,_,_,_) -> h
| Rocq_tProj(h,s,_,_) -> h
| Rocq_tFix(h,s,_,_) -> h
| Rocq_tCoFix(h,s,_,_) -> h
| Rocq_tInt(h,s,_) -> h
| Rocq_tFloat(h,s,_) -> h
| Rocq_tString(h,s,_) -> h
| Rocq_tArray(h,s,_,_,_,_) -> h
| Rocq_tNat(h,s,_,_) -> h
| Rocq_tStr(h,s,_,_,_) -> h
let cached_metadata = function
| Rocq_tRel(h,s,_) -> s
| Rocq_tVar(h,s,_) -> s
| Rocq_tEvar(h,s,_,_) -> s
| Rocq_tSort(h,s,_) -> s
| Rocq_tCast(h,s,_,_,_) -> s
| Rocq_tProd(h,s,_,_,_) -> s
| Rocq_tLambda(h,s,_,_,_) -> s
| Rocq_tLetIn(h,s,_,_,_,_) -> s
| Rocq_tApp(h,s,_,_) -> s
| Rocq_tConst(h,s,_,_) -> s
| Rocq_tInd(h,s,_,_) -> s
| Rocq_tConstruct(h,s,_,_,_) -> s
| Rocq_tCase(h,s,_,_,_,_) -> s
| Rocq_tProj(h,s,_,_) -> s
| Rocq_tFix(h,s,_,_) -> s
| Rocq_tCoFix(h,s,_,_) -> s
| Rocq_tInt(h,s,_) -> s
| Rocq_tFloat(h,s,_) -> s
| Rocq_tString(h,s,_) -> s
| Rocq_tArray(h,s,_,_,_,_) -> s
| Rocq_tNat(h,s,_,_) -> s
| Rocq_tStr(h,s,_,_,_) -> s

let cached_summary t = let payload=(cached_metadata t) lsr 2 in if payload=0 then -1 else if payload=1 then max_int else payload-2
(* Two low bits describe the exact dispatch traversal; the upper payload is
   0 for noncanonical spines, 1 for unknown range, or cutoff+2. Cutoffs are
   bounded by cached_syntax_limit, including on 32-bit OCaml. *)
let cached_literal_flags t=(cached_metadata t) land 3
let cached_demand_literal t = cached_literal_flags t land 1 <> 0
let cached_demand_constant t = cached_literal_flags t land 2 <> 0
let cached_pack_summary summary flags = ((if summary<0 then 0 else if summary=max_int then 1 else summary+2) lsl 2) lor flags
(* -1: noncanonical application spine; max_int: conservatively unknown range.
   Otherwise the integer is the exact least supportedness cutoff.  Oversized
   ranges are never truncated into a positive answer: the getter falls back. *)
let cached_syntax_limit = 1048576
let cached_syntax_join a b = if a < 0 || b < 0 then -1 else Stdlib.max a b
let cached_syntax_under n x = if x < 0 || x = max_int then x else Stdlib.max 0 (x-n)
let rec cached_syntax_rel acc = function
 | Datatypes.O -> acc
 | Datatypes.S x -> if acc >= cached_syntax_limit then max_int else cached_syntax_rel (acc+1) x
let cached_syntax_many xs = Stdlib.List.fold_left (fun a t -> cached_syntax_join a (cached_summary t)) 0 xs
let cached_syntax_definitions ds =
 let n=Stdlib.List.length ds in
 Stdlib.List.fold_left (fun a d -> cached_syntax_join a
  (cached_syntax_join (cached_summary d.dtype) (cached_syntax_under n (cached_summary d.dbody)))) 0 ds
let cached_syntax_case p c bs =
 let params=cached_syntax_many p.pparams in
 let ret=cached_syntax_under (Stdlib.List.length p.pcontext) (cached_summary p.preturn) in
 let inv=match p.pinvert with None->0|Some xs->cached_syntax_many xs in
 Stdlib.List.fold_left (fun a b -> cached_syntax_join a
  (cached_syntax_under (Stdlib.List.length b.bcontext) (cached_summary b.bbody)))
  (cached_syntax_join (cached_syntax_join params ret) (cached_syntax_join inv (cached_summary c))) bs
let rec cached_syntax_below bound = function
 | _ when bound=0 -> true
 | Datatypes.O -> false
 | Datatypes.S k -> cached_syntax_below (bound-1) k
let cached_supported k term compute =
 let summary=cached_summary term in
 if summary<0 then false else if summary=max_int then compute() else cached_syntax_below summary k
let hash_mix a b = ((a * 65599) lxor b) land max_int
let hash_meta = Hashtbl.hash
let hash_list init xs = Stdlib.List.fold_left(fun h t->hash_mix h(cached_hash t))init xs

(* Exact sharing of immutable syntax. Hashes only select a bucket: all logical
   fields must match, and recursive children must already be physically equal.
   Primitive floats/integers are compared conservatively by physical identity;
   numeric float equality would identify signed zeros and mishandle NaNs.
   Weak entries retain no term. Clearing at capacity changes reuse only. *)
let rec cached_same_children xs ys = match xs,ys with
 | [],[] -> true
 | a::xs,b::ys -> a == b && cached_same_children xs ys
 | _ -> false

let rec cached_same_list equal xs ys = match xs,ys with
 | [],[] -> true
 | a::xs,b::ys -> equal a b && cached_same_list equal xs ys
 | _ -> false
let cached_same_optional xs ys = match xs,ys with
 | None,None -> true
 | Some xs,Some ys -> cached_same_children xs ys
 | _ -> false
let cached_same_predicate p q =
 p.puinst=q.puinst && p.pcontext=q.pcontext &&
 cached_same_children p.pparams q.pparams && p.preturn==q.preturn &&
 cached_same_optional p.pinvert q.pinvert
let cached_same_branch b c=b.bcontext=c.bcontext && b.bbody==c.bbody
let cached_same_def d e=d.dname=e.dname && d.dtype==e.dtype && d.dbody==e.dbody && d.rarg=e.rarg

let cached_same_node a b =
 a == b || (cached_hash a = cached_hash b && cached_metadata a = cached_metadata b && match a,b with
 | Rocq_tRel(_,_,a),Rocq_tRel(_,_,b) -> a=b
 | Rocq_tVar(_,_,a),Rocq_tVar(_,_,b) -> a=b
 | Rocq_tEvar(_,_,a,xs),Rocq_tEvar(_,_,b,ys) -> a=b && cached_same_children xs ys
 | Rocq_tSort(_,_,a),Rocq_tSort(_,_,b) -> a=b
 | Rocq_tCast(_,_,a,k,t),Rocq_tCast(_,_,b,l,u) -> a==b && k=l && t==u
 | Rocq_tProd(_,_,n,a,b),Rocq_tProd(_,_,m,c,d)
 | Rocq_tLambda(_,_,n,a,b),Rocq_tLambda(_,_,m,c,d) -> n=m && a==c && b==d
 | Rocq_tLetIn(_,_,n,a,b,c),Rocq_tLetIn(_,_,m,d,e,f) -> n=m && a==d && b==e && c==f
 | Rocq_tApp(_,_,f,xs),Rocq_tApp(_,_,g,ys) -> f==g && cached_same_children xs ys
 | Rocq_tConst(_,_,k,u),Rocq_tConst(_,_,l,v) -> k=l && u=v
 | Rocq_tInd(_,_,i,u),Rocq_tInd(_,_,j,v) -> i=j && u=v
 | Rocq_tConstruct(_,_,i,k,u),Rocq_tConstruct(_,_,j,l,v) -> i=j && k=l && u=v
 | Rocq_tCase(_,_,ci,p,c,bs),Rocq_tCase(_,_,cj,q,d,cs) -> ci=cj && cached_same_predicate p q && c==d && cached_same_list cached_same_branch bs cs
 | Rocq_tProj(_,_,p,a),Rocq_tProj(_,_,q,b) -> p=q && a==b
 | Rocq_tFix(_,_,ds,i),Rocq_tFix(_,_,es,j)
 | Rocq_tCoFix(_,_,ds,i),Rocq_tCoFix(_,_,es,j) -> cached_same_list cached_same_def ds es && i=j
 | Rocq_tInt(_,_,a),Rocq_tInt(_,_,b) -> a==b
 | Rocq_tFloat(_,_,a),Rocq_tFloat(_,_,b) -> a==b
 | Rocq_tString(_,_,a),Rocq_tString(_,_,b) -> a=b
 | Rocq_tArray(_,_,u,xs,d,t),Rocq_tArray(_,_,v,ys,e,s) -> u=v && cached_same_children xs ys && d==e && t==s
 | Rocq_tNat(_,_,i,n),Rocq_tNat(_,_,j,m) -> i=j && Z.equal n m
 | Rocq_tStr(_,_,n,p,x),Rocq_tStr(_,_,m,q,y) ->
   n=m && p=q && (match x,y with None,None -> true | Some a,Some b -> a==b | _ -> false)
 | _ -> false)
module CachedExactTerms = Weak.Make(struct type t=term let equal=cached_same_node let hash=cached_hash end)
let cached_intern_table=CachedExactTerms.create 65536
let cached_intern_writes=ref 0
let cached_intern_clears=ref 0
let cached_intern_limit = 1000000
let cached_intern_stats () = !cached_intern_writes, !cached_intern_clears, cached_intern_limit
(* RecentIntern.v proves the extracted protocol refines the original table.
   The native operations below interpret its primitive table operations. *)
let cached_recent_nodes = Weak.create Recent_intern.capacity

let cached_clear_table () =
 CachedExactTerms.clear cached_intern_table;
 cached_intern_writes := 0;
 incr cached_intern_clears

let cached_add node () =
 CachedExactTerms.add cached_intern_table node;
 incr cached_intern_writes

let cached_intern_exact node =
 Recent_intern.intern cached_same_node node (Recent_intern.slot (cached_hash node))
   (fun slot () -> Weak.get cached_recent_nodes slot)
   (fun term () -> CachedExactTerms.find_opt cached_intern_table term)
   (fun () -> !cached_intern_writes >= cached_intern_limit)
   cached_clear_table (fun () -> Weak.fill cached_recent_nodes 0 Recent_intern.capacity None)
   cached_add (fun slot entry () -> Weak.set cached_recent_nodes slot entry)
   (fun canonical () -> canonical) ()

(* The bounded structural hash of a Peano index loses its value once the
   successor chain exceeds the traversal limit. Reuse the support bound
   computed for this node. Saturated bounds can still collide, as usual
   the interner checks the complete index before reusing a node. *)
let cached_Rocq_tRel x =
  let bound = cached_syntax_rel 1 x in
  cached_intern_exact (Rocq_tRel (hash_mix 1 bound, cached_pack_summary bound 0, x))

let cached_Rocq_tVar x = cached_intern_exact ( Rocq_tVar(hash_mix 2(hash_meta x),cached_pack_summary 0 0,x))

let cached_Rocq_tEvar i xs = cached_intern_exact ( Rocq_tEvar(hash_list(hash_mix 3(hash_meta i))xs,cached_pack_summary ((cached_syntax_many xs)) (0),i,xs))

let cached_Rocq_tSort s = cached_intern_exact ( Rocq_tSort(hash_mix 4(hash_meta s),cached_pack_summary 0 0,s))

let cached_Rocq_tCast a k b = cached_intern_exact ( Rocq_tCast(hash_mix(hash_mix(hash_mix 5(hash_meta k))(cached_hash a))(cached_hash b),cached_pack_summary ((cached_syntax_join (cached_summary a) (cached_summary b))) (0),a,k,b))

let cached_Rocq_tProd n a b = cached_intern_exact ( Rocq_tProd(hash_mix(hash_mix(hash_mix 6(hash_meta n))(cached_hash a))(cached_hash b),cached_pack_summary ((cached_syntax_join (cached_summary a) (cached_syntax_under 1 (cached_summary b)))) (0),n,a,b))

let cached_Rocq_tLambda n a b = cached_intern_exact ( Rocq_tLambda(hash_mix(hash_mix(hash_mix 7(hash_meta n))(cached_hash a))(cached_hash b),cached_pack_summary ((cached_syntax_join (cached_summary a) (cached_syntax_under 1 (cached_summary b)))) (0),n,a,b))

let cached_Rocq_tLetIn n a b c = cached_intern_exact ( Rocq_tLetIn(hash_mix(hash_mix(hash_mix(hash_mix 8(hash_meta n))(cached_hash a))(cached_hash b))(cached_hash c),cached_pack_summary ((cached_syntax_join (cached_syntax_join (cached_summary a) (cached_summary b)) (cached_syntax_under 1 (cached_summary c)))) (cached_literal_flags a lor cached_literal_flags c),n,a,b,c))

let cached_Rocq_tApp f xs = cached_intern_exact ( Rocq_tApp(hash_list(hash_mix 9(cached_hash f))xs,cached_pack_summary (((match f,xs with Rocq_tApp _,_ | _,[] -> -1 | _ -> cached_syntax_join (cached_summary f) (cached_syntax_many xs)))) (Stdlib.List.fold_left(fun bits x->bits lor cached_literal_flags x)(cached_literal_flags f) xs),f,xs))

let cached_Rocq_tConst k u = cached_intern_exact ( Rocq_tConst(hash_mix 10(hash_meta(k,u)),cached_pack_summary 0 2,k,u))

let cached_Rocq_tInd i u = cached_intern_exact ( Rocq_tInd(hash_mix 11(hash_meta(i,u)),cached_pack_summary 0 0,i,u))

let cached_Rocq_tConstruct i j u = cached_intern_exact ( Rocq_tConstruct(hash_mix 12(hash_meta(i,j,u)),cached_pack_summary 0 0,i,j,u))

let cached_Rocq_tCase ci p c bs = cached_intern_exact (
 let h=hash_mix 13(hash_meta(ci,p.puinst,p.pcontext,Stdlib.List.map(fun b->b.bcontext)bs))in
 let h=hash_list(hash_mix(hash_list h p.pparams)(cached_hash p.preturn))(match p.pinvert with None->[]|Some xs->xs)in
 let h=Stdlib.List.fold_left(fun h b->hash_mix h(cached_hash b.bbody))(hash_mix h(cached_hash c))bs in
 Rocq_tCase(h,cached_pack_summary ((cached_syntax_case p c bs)) (0),ci,p,c,bs))

let cached_Rocq_tProj p c = cached_intern_exact ( Rocq_tProj(hash_mix(hash_mix 14(hash_meta p))(cached_hash c),cached_pack_summary ((cached_summary c)) (cached_literal_flags c),p,c))

let hash_defs h ds = Stdlib.List.fold_left(fun h d->hash_mix(hash_mix(hash_mix h(hash_meta(d.dname,d.rarg)))(cached_hash d.dtype))(cached_hash d.dbody))h ds
let cached_Rocq_tFix ds i = cached_intern_exact ( Rocq_tFix(hash_defs(hash_mix 15(hash_meta i))ds,cached_pack_summary ((cached_syntax_definitions ds)) (0),ds,i))

let cached_Rocq_tCoFix ds i = cached_intern_exact ( Rocq_tCoFix(hash_defs(hash_mix 16(hash_meta i))ds,cached_pack_summary ((cached_syntax_definitions ds)) (0),ds,i))

let cached_Rocq_tInt x = cached_intern_exact ( Rocq_tInt(hash_mix 17(hash_meta x),cached_pack_summary 0 0,x))

let cached_Rocq_tFloat x = cached_intern_exact ( Rocq_tFloat(hash_mix 18(hash_meta x),cached_pack_summary 0 0,x))

let cached_Rocq_tString x = cached_intern_exact ( Rocq_tString(hash_mix 19(hash_meta x),cached_pack_summary 0 0,x))

let cached_Rocq_tArray u xs d t = cached_intern_exact ( Rocq_tArray(hash_mix(hash_mix(hash_list(hash_mix 20(hash_meta u))xs)(cached_hash d))(cached_hash t),cached_pack_summary ((cached_syntax_join (cached_syntax_join (cached_syntax_many xs) (cached_summary d)) (cached_summary t))) (0),u,xs,d,t))

let cached_Rocq_tNat i n = cached_intern_exact ( Rocq_tNat(hash_mix(hash_mix 21(hash_meta i))(Z.hash n),cached_pack_summary 0 1,i,n))

(* A string literal: hashed by its payload and expansion; its summary is its expansion's, and it demands a literal. *)
let cached_Rocq_tStr n p x = cached_intern_exact ( Rocq_tStr(hash_mix(hash_mix 22(hash_meta p))(cached_hash x),cached_pack_summary ((cached_summary x)) 1,n,p,Some x))

let cached_deferred_string_literal n p =
 cached_intern_exact (Rocq_tStr(hash_mix 22 (hash_meta p), cached_pack_summary 0 1, n, p, None))

let cached_is_deferred_string = function
 | Rocq_tStr (_, _, _, _, None) -> true
 | _ -> false

(* Forcing keeps the stored representation immutable. The weak cache shares
   the materialized list across reads without retaining unused literals. *)
module CachedStringExpansions = Ephemeron.K2.Make
   (struct type t = StringLit.string_names let equal a b = a == b let hash = Hashtbl.hash end)
   (struct type t = StringLit.string_payload let equal a b = a == b let hash = Hashtbl.hash end)

let cached_string_expansions = CachedStringExpansions.create 32

let cached_force_string_expansion names payload = function
 | Some expansion -> expansion
 | None ->
   match CachedStringExpansions.find_opt cached_string_expansions (names, payload) with
   | Some expansion -> expansion
   | None ->
     let open StringLit in
     let char = cached_Rocq_tInd names.sn_char [] in
     let nat = { inductive_mind = names.sn_nat; inductive_ind = O } in
     let of_nat = cached_Rocq_tConst names.sn_of_nat [] in
     let nil = cached_Rocq_tConstruct names.sn_list O names.sn_list_univ in
     let cons = cached_Rocq_tConstruct names.sn_list (S O) names.sn_list_univ in
     let chars = Stdlib.List.fold_left (fun rest scalar ->
       let character = cached_Rocq_tApp of_nat [cached_Rocq_tNat nat scalar] in
       cached_Rocq_tApp cons [char; character; rest])
       (cached_Rocq_tApp nil [char]) (Stdlib.List.rev payload) in
     let expansion = cached_Rocq_tApp (cached_Rocq_tConst names.sn_of_list []) [chars] in
     CachedStringExpansions.replace cached_string_expansions (names, payload) expansion;
     expansion

(* Reuse only reference-computed lifting/substitution/closedness results within one root
   operation. Parameter identity and exact binder depth are part of the key.
   Nested operations restore the previous scope even on an exception; a cache
   capacity never limits execution or changes its result. *)

(* A unary depth fits in an OCaml int: each successor occupies a heap block.
   The bounded polymorphic hash gives deep unary depths identical hashes. *)
let rec cached_depth_int acc = function
 | O -> acc
 | S k -> cached_depth_int (acc + 1) k

module CachedTransformKeys = Hashtbl.Make(struct
 type t = term * int
 let equal (a,k) (b,l) = a == b && k = l
 let hash (a,k) = hash_mix (cached_hash a) k
end)
let cached_lift_scope=ref None
let cached_subst_scope=ref None
let cached_closed_scope=ref None
(* Subtree shortcut. A summary in [0, max_int) is the exact least cutoff at
   which the term is closed and certifies a canonical application spine (the
   same reading as [cached_supported]). Below that cutoff lifting and
   substitution return the term itself and closedness is true; closedness is
   false at any smaller depth. Unknown or noncanonical summaries decide
   nothing. This is trusted, like the memo: see TO_REVIEW.md. *)
let cached_known_same term closed = if closed then Some term else None
let cached_known_closed _ closed = Some closed
let cached_transform current parameter k term known compute =
 let summary = cached_summary term in
 match (if summary < 0 || summary = max_int then None
        else known term (cached_syntax_below summary k)) with
 | Some answer -> answer
 | None ->
 let use table =
  let key = term, cached_depth_int 0 k in
  match CachedTransformKeys.find_opt table key with
  | Some answer -> answer
  | None -> let answer=compute () in
    if CachedTransformKeys.length table<100000 then CachedTransformKeys.replace table key answer;
    answer in
 (* Atomic nodes have no repeated subtrees to traverse. *)
 match term with
 | Rocq_tRel _ | Rocq_tVar _ | Rocq_tSort _ | Rocq_tConst _
 | Rocq_tInd _ | Rocq_tConstruct _ | Rocq_tInt _ | Rocq_tFloat _
 | Rocq_tString _ | Rocq_tNat _ -> compute ()
 | _ -> match !current with
 | Some (same,table) when same==parameter -> use table
 | previous ->
   let table=CachedTransformKeys.create 16 in
   current:=Some(parameter,table);
   Fun.protect ~finally:(fun()->current:=previous) (fun()->use table)
