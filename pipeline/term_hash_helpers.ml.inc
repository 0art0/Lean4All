(* Distributed under the terms of the MIT license. *)
(* Inserted after Ast.term; child hashes are already present. *)
let cached_hash = function
| Rocq_tRel(h,_) | Rocq_tVar(h,_) | Rocq_tEvar(h,_,_) | Rocq_tSort(h,_)
| Rocq_tCast(h,_,_,_) | Rocq_tProd(h,_,_,_) | Rocq_tLambda(h,_,_,_)
| Rocq_tLetIn(h,_,_,_,_) | Rocq_tApp(h,_,_) | Rocq_tConst(h,_,_)
| Rocq_tInd(h,_,_) | Rocq_tConstruct(h,_,_,_) | Rocq_tCase(h,_,_,_,_)
| Rocq_tProj(h,_,_) | Rocq_tFix(h,_,_) | Rocq_tCoFix(h,_,_)
| Rocq_tInt(h,_) | Rocq_tFloat(h,_) | Rocq_tString(h,_)
| Rocq_tArray(h,_,_,_,_) | Rocq_tNat(h,_,_) -> h
let hash_mix a b = ((a * 65599) lxor b) land max_int
let hash_meta = Hashtbl.hash
let hash_list init xs = Stdlib.List.fold_left(fun h t->hash_mix h(cached_hash t))init xs
let cached_Rocq_tRel x = Rocq_tRel(hash_mix 1(hash_meta x),x)
let cached_Rocq_tVar x = Rocq_tVar(hash_mix 2(hash_meta x),x)
let cached_Rocq_tEvar i xs = Rocq_tEvar(hash_list(hash_mix 3(hash_meta i))xs,i,xs)
let cached_Rocq_tSort s = Rocq_tSort(hash_mix 4(hash_meta s),s)
let cached_Rocq_tCast a k b = Rocq_tCast(hash_mix(hash_mix(hash_mix 5(hash_meta k))(cached_hash a))(cached_hash b),a,k,b)
let cached_Rocq_tProd n a b = Rocq_tProd(hash_mix(hash_mix(hash_mix 6(hash_meta n))(cached_hash a))(cached_hash b),n,a,b)
let cached_Rocq_tLambda n a b = Rocq_tLambda(hash_mix(hash_mix(hash_mix 7(hash_meta n))(cached_hash a))(cached_hash b),n,a,b)
let cached_Rocq_tLetIn n a b c = Rocq_tLetIn(hash_mix(hash_mix(hash_mix(hash_mix 8(hash_meta n))(cached_hash a))(cached_hash b))(cached_hash c),n,a,b,c)
let cached_Rocq_tApp f xs = Rocq_tApp(hash_list(hash_mix 9(cached_hash f))xs,f,xs)
let cached_Rocq_tConst k u = Rocq_tConst(hash_mix 10(hash_meta(k,u)),k,u)
let cached_Rocq_tInd i u = Rocq_tInd(hash_mix 11(hash_meta(i,u)),i,u)
let cached_Rocq_tConstruct i j u = Rocq_tConstruct(hash_mix 12(hash_meta(i,j,u)),i,j,u)
let cached_Rocq_tCase ci p c bs =
 let h=hash_mix 13(hash_meta(ci,p.puinst,p.pcontext,Stdlib.List.map(fun b->b.bcontext)bs))in
 let h=hash_list(hash_mix(hash_list h p.pparams)(cached_hash p.preturn))(match p.pinvert with None->[]|Some xs->xs)in
 let h=Stdlib.List.fold_left(fun h b->hash_mix h(cached_hash b.bbody))(hash_mix h(cached_hash c))bs in
 Rocq_tCase(h,ci,p,c,bs)
let cached_Rocq_tProj p c = Rocq_tProj(hash_mix(hash_mix 14(hash_meta p))(cached_hash c),p,c)
let hash_defs h ds = Stdlib.List.fold_left(fun h d->hash_mix(hash_mix(hash_mix h(hash_meta(d.dname,d.rarg)))(cached_hash d.dtype))(cached_hash d.dbody))h ds
let cached_Rocq_tFix ds i = Rocq_tFix(hash_defs(hash_mix 15(hash_meta i))ds,ds,i)
let cached_Rocq_tCoFix ds i = Rocq_tCoFix(hash_defs(hash_mix 16(hash_meta i))ds,ds,i)
let cached_Rocq_tInt x = Rocq_tInt(hash_mix 17(hash_meta x),x)
let cached_Rocq_tFloat x = Rocq_tFloat(hash_mix 18(hash_meta x),x)
let cached_Rocq_tString x = Rocq_tString(hash_mix 19(hash_meta x),x)
let cached_Rocq_tArray u xs d t = Rocq_tArray(hash_mix(hash_mix(hash_list(hash_mix 20(hash_meta u))xs)(cached_hash d))(cached_hash t),u,xs,d,t)
let cached_Rocq_tNat i n = Rocq_tNat(hash_mix(hash_mix 21(hash_meta i))(Z.hash n),i,n)
