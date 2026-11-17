(* Distributed under the terms of the MIT license. *)
(* Inserted after Ast.term; child hashes and supportedness summaries are already present. *)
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
let cached_summary = function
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
let cached_Rocq_tRel x = Rocq_tRel(hash_mix 1(hash_meta x),(cached_syntax_rel 1 x),x)
let cached_Rocq_tVar x = Rocq_tVar(hash_mix 2(hash_meta x),(0),x)
let cached_Rocq_tEvar i xs = Rocq_tEvar(hash_list(hash_mix 3(hash_meta i))xs,(cached_syntax_many xs),i,xs)
let cached_Rocq_tSort s = Rocq_tSort(hash_mix 4(hash_meta s),(0),s)
let cached_Rocq_tCast a k b = Rocq_tCast(hash_mix(hash_mix(hash_mix 5(hash_meta k))(cached_hash a))(cached_hash b),(cached_syntax_join (cached_summary a) (cached_summary b)),a,k,b)
let cached_Rocq_tProd n a b = Rocq_tProd(hash_mix(hash_mix(hash_mix 6(hash_meta n))(cached_hash a))(cached_hash b),(cached_syntax_join (cached_summary a) (cached_syntax_under 1 (cached_summary b))),n,a,b)
let cached_Rocq_tLambda n a b = Rocq_tLambda(hash_mix(hash_mix(hash_mix 7(hash_meta n))(cached_hash a))(cached_hash b),(cached_syntax_join (cached_summary a) (cached_syntax_under 1 (cached_summary b))),n,a,b)
let cached_Rocq_tLetIn n a b c = Rocq_tLetIn(hash_mix(hash_mix(hash_mix(hash_mix 8(hash_meta n))(cached_hash a))(cached_hash b))(cached_hash c),(cached_syntax_join (cached_syntax_join (cached_summary a) (cached_summary b)) (cached_syntax_under 1 (cached_summary c))),n,a,b,c)
let cached_Rocq_tApp f xs = Rocq_tApp(hash_list(hash_mix 9(cached_hash f))xs,((match f,xs with Rocq_tApp _,_ | _,[] -> -1 | _ -> cached_syntax_join (cached_summary f) (cached_syntax_many xs))),f,xs)
let cached_Rocq_tConst k u = Rocq_tConst(hash_mix 10(hash_meta(k,u)),(0),k,u)
let cached_Rocq_tInd i u = Rocq_tInd(hash_mix 11(hash_meta(i,u)),(0),i,u)
let cached_Rocq_tConstruct i j u = Rocq_tConstruct(hash_mix 12(hash_meta(i,j,u)),(0),i,j,u)
let cached_Rocq_tCase ci p c bs =
 let h=hash_mix 13(hash_meta(ci,p.puinst,p.pcontext,Stdlib.List.map(fun b->b.bcontext)bs))in
 let h=hash_list(hash_mix(hash_list h p.pparams)(cached_hash p.preturn))(match p.pinvert with None->[]|Some xs->xs)in
 let h=Stdlib.List.fold_left(fun h b->hash_mix h(cached_hash b.bbody))(hash_mix h(cached_hash c))bs in
 Rocq_tCase(h,(cached_syntax_case p c bs),ci,p,c,bs)
let cached_Rocq_tProj p c = Rocq_tProj(hash_mix(hash_mix 14(hash_meta p))(cached_hash c),(cached_summary c),p,c)
let hash_defs h ds = Stdlib.List.fold_left(fun h d->hash_mix(hash_mix(hash_mix h(hash_meta(d.dname,d.rarg)))(cached_hash d.dtype))(cached_hash d.dbody))h ds
let cached_Rocq_tFix ds i = Rocq_tFix(hash_defs(hash_mix 15(hash_meta i))ds,(cached_syntax_definitions ds),ds,i)
let cached_Rocq_tCoFix ds i = Rocq_tCoFix(hash_defs(hash_mix 16(hash_meta i))ds,(cached_syntax_definitions ds),ds,i)
let cached_Rocq_tInt x = Rocq_tInt(hash_mix 17(hash_meta x),(0),x)
let cached_Rocq_tFloat x = Rocq_tFloat(hash_mix 18(hash_meta x),(0),x)
let cached_Rocq_tString x = Rocq_tString(hash_mix 19(hash_meta x),(0),x)
let cached_Rocq_tArray u xs d t = Rocq_tArray(hash_mix(hash_mix(hash_list(hash_mix 20(hash_meta u))xs)(cached_hash d))(cached_hash t),(cached_syntax_join (cached_syntax_join (cached_syntax_many xs) (cached_summary d)) (cached_summary t)),u,xs,d,t)
let cached_Rocq_tNat i n = Rocq_tNat(hash_mix(hash_mix 21(hash_meta i))(Z.hash n),(0),i,n)
