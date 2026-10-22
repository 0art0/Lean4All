(* Syntax translation and metadata reconstruction. This is an untrusted
   importer: only the extracted environment checker decides acceptance. *)
open Metalean_checker.Ast
open Template_util
module E = Lean_export
module B = MC.BasicAst
module T = MC.TemplateBasicAst
module U = MC.Universes
module S = U.Sort

type symbol = C of E.constant | I of E.inductive | K of E.inductive * int
            | R of E.inductive * E.recursor | Q of E.quotient
type state = { source : E.t; symbols : (E.name,symbol) Hashtbl.t;
  globals : (MC.Kernames.kername,MC.Ast.Env.global_decl) Hashtbl.t;
  busy : (E.name * int,unit) Hashtbl.t;
  done_ : (E.name * int,unit) Hashtbl.t;
  mutable declarations : MC.Ast.Env.global_declarations;
  mutable steps : int }
let tick st = st.steps <- st.steps-1;
  if st.steps<0 then E.error "direct import exceeded its translation budget"
let lookup st k = match Hashtbl.find_opt st.globals k with Some d->d
  | None -> E.error "missing translated declaration %s" (unstring(snd k))
let idecl st i = match lookup st i.MC.Kernames.inductive_mind with
  | Env.InductiveDecl m -> m,List.hd m.Env.ind_bodies
  | _ -> E.error "expected inductive declaration"
let push st k d = Hashtbl.replace st.globals k d; st.declarations<-(k,d)::st.declarations
let symbol st n = match Hashtbl.find_opt st.symbols n with Some s->s
  | None -> E.error "unexported dependency %s" (E.show n)
let univs = function C c->c.E.univs | I i | K(i,_) -> i.E.iunivs
  | R(_,r)->r.E.runivs | Q q->q.E.qunivs

let rec level st env l =
  tick st;
  match E.at st.source.levels "level" l with
  | E.Zero -> S.Rocq_sSProp
  | E.Param n -> (match List.assoc_opt n env with Some u->u
      | None -> E.reject "unbound universe %s" (E.show n))
  | E.Succ l -> S.super(level st env l)
  | E.Max(a,b) -> S.sup_ U.Universe.sup (level st env a) (level st env b)
  | E.IMax(a,b) -> let v=level st env b in
      if S.is_sprop v then v else S.sup_ U.Universe.sup (level st env a) v
let mask us = List.mapi(fun i u->if S.is_sprop u then 1 lsl i else 0) us
  |> List.fold_left (lor) 0
let instance us = List.filter_map(function S.Rocq_sType u->Some u
  | S.Rocq_sSProp->None | _ -> E.error "unexpected Prop universe") us
let universe_context ns mask =
  if List.length ns>12 then E.error "too many sort-polymorphic universes";
  let index=ref 0 and names=ref [] and cs=ref U.UnivConstraintSet.empty in
  let env=List.mapi(fun i n -> n,if mask land (1 lsl i)<>0 then S.Rocq_sSProp else begin
    let l=U.Level.Rocq_lvar(nat !index) in incr index;
    names:= !names @ [B.Rocq_nNamed(string(E.show n))];
    let u=U.Universe.of_level l in
    cs:=U.UnivConstraintSet.add (U.UnivConstraint.make type1 MC.UnivConstraintType.ConstraintType.Le u) !cs;
    S.Rocq_sType u end) ns in
  env,U.Polymorphic_ctx(U.AUContext.make !names !cs)

(* A small weak-head evaluator is used only to discover binder relevances and
   projection metadata. Failure here declines import; its results are checked
   independently by the environment checker. *)
let rec whnf st t =
  tick st;
  match t with
  | Rocq_tCast(c,_,_) -> whnf st c
  | Rocq_tLetIn(_,v,_,b) -> whnf st (subst [v] b)
  | Rocq_tConst(k,u) -> (match lookup st k with
      | Env.ConstantDecl {Env.cst_body=Some b;_} -> whnf st (inst u b)
      | _ -> t)
  | Rocq_tApp(f,args) ->
      let f=whnf st f in
      (match f,args with
       | Rocq_tLambda(_,_,b),x::xs -> whnf st (app (subst [x] b) xs)
       | Rocq_tApp(g,xs),ys -> whnf st (app g (xs@ys))
       | Rocq_tFix(ds,i),_ ->
         let d=List.nth ds (int i) in let k=int d.T.rarg in
         if List.length args<=k then app f args else
         let domains,_=products d.T.dtype in
         if (List.nth domains k).T.decl_name.B.binder_relevance=B.Irrelevant then app f args else
         let h,_=deapp(whnf st (List.nth args k)) in
         (match h with Rocq_tConstruct _ ->
           let fs=List.mapi(fun i _->Rocq_tFix(ds,nat i))ds |> List.rev in
           whnf st (app (subst fs d.T.dbody) args)
          | _ -> app f args)
       | _ -> app f args)
  | Rocq_tProj(p,c) ->
      let c=whnf st c in let h,args=deapp c in
      (match h with Rocq_tConstruct _ -> whnf st(List.nth args (int p.MC.Kernames.proj_npars+int p.MC.Kernames.proj_arg))
       | _ -> Rocq_tProj(p,c))
  | Rocq_tCase(ci,p,c,bs) ->
      let c=whnf st c in let h,args=deapp c in
      (match h with Rocq_tConstruct(i,k,_) when i=ci.B.ci_ind ->
        let b=List.nth bs (int k) in
        whnf st (subst (List.rev(drop(int ci.B.ci_npar) args)) b.bbody)
       | _ -> Rocq_tCase(ci,p,c,bs))
  | _ -> t

let apply_type st ty args = List.fold_left(fun ty arg ->
  match whnf st ty with Rocq_tProd(_,_,b)->subst[arg]b
  | _ -> E.reject "application has a non-function type") ty args
let rec infer st ctx t =
  tick st;
  match t with
  | Rocq_tRel n -> lift(int n+1) (List.nth ctx (int n)).T.decl_type
  | Rocq_tSort s -> Rocq_tSort(S.super s)
  | Rocq_tConst(k,u) -> (match lookup st k with Env.ConstantDecl d->inst u d.Env.cst_type
      | _ -> E.error "constant reference names an inductive")
  | Rocq_tInd(i,u) -> let _,d=idecl st i in inst u d.Env.ind_type
  | Rocq_tConstruct(i,k,u) -> let _,d=idecl st i in
      inst u (List.nth d.Env.ind_ctors (int k)).Env.cstr_type
  | Rocq_tApp(f,args) -> apply_type st (infer st ctx f) args
  | Rocq_tLambda(n,a,b) -> Rocq_tProd(n,a,infer st (Env.vass n a::ctx) b)
  | Rocq_tProd(n,a,b) -> let sa=sort st ctx a in
      let sb=sort st (Env.vass n a::ctx) b in Rocq_tSort(S.sort_of_product sa sb)
  | Rocq_tLetIn(n,v,a,b) -> subst[v] (infer st (Env.vdef n v a::ctx) b)
  | Rocq_tCast(_,_,ty) -> ty
  | Rocq_tFix(ds,i) | Rocq_tCoFix(ds,i) -> (List.nth ds(int i)).T.dtype
  | Rocq_tProj(p,c) ->
      let h,args=deapp(whnf st(infer st ctx c)) in
      (match h with Rocq_tInd(i,u) ->
        if i<>p.MC.Kernames.proj_ind then E.error "projection type mismatch";
        let m,d=idecl st i in
        let fields=List.rev (List.hd d.Env.ind_ctors).Env.cstr_args in
        let k=int p.MC.Kernames.proj_arg in
        let prev=List.init k(fun j->Rocq_tProj({p with MC.Kernames.proj_arg=nat j},c)) in
        subst (List.rev prev @ List.rev(take(int m.Env.ind_npars)args))
          (inst u (List.nth fields k).T.decl_type)
       | _ -> E.error "cannot infer projection scrutinee")
  | Rocq_tCase(ci,p,c,_) ->
      let _,args=deapp(whnf st(infer st ctx c)) in
      subst (c::List.rev(drop(int ci.B.ci_npar)args)) p.preturn
  | _ -> E.error "cannot infer unsupported Template syntax"
and sort st ctx a = match whnf st (infer st ctx a) with
  | Rocq_tSort s -> s | _ -> E.reject "cannot discover the sort of a binder type"

let annotate_name st ctx n a = {n with B.binder_relevance=relevance(sort st ctx a)}
let telescope _st ctx pars ds =
  List.fold_left(fun (ctx,acc) d ->
    let a=MC.Ast.subst (List.rev pars) (nat(List.length acc)) d.T.decl_type in
    let d={d with T.decl_type=a} in d::ctx,acc@[d]) (ctx,[]) ds
let rec annotate st ctx t =
  tick st;
  match t with
  | Rocq_tProd(n,a,b) -> let a=annotate st ctx a in let n=annotate_name st ctx n a in
      Rocq_tProd(n,a,annotate st (Env.vass n a::ctx)b)
  | Rocq_tLambda(n,a,b) -> let a=annotate st ctx a in let n=annotate_name st ctx n a in
      Rocq_tLambda(n,a,annotate st (Env.vass n a::ctx)b)
  | Rocq_tLetIn(n,v,a,b) -> let a=annotate st ctx a in let n=annotate_name st ctx n a in
      let v=annotate st ctx v in Rocq_tLetIn(n,v,a,annotate st (Env.vdef n v a::ctx)b)
  | Rocq_tApp(Rocq_tVar encoded,c::rest) ->
      let encoded=unstring encoded in
      if not(String.starts_with ~prefix:"projection:" encoded) then E.error "unsupported free variable";
      let split=String.rindex encoded ':' in
      let name=String.sub encoded 11 (split-11) in
      let k=int_of_string(String.sub encoded (split+1)(String.length encoded-split-1)) in
      let c=annotate st ctx c in
      let h,_=deapp(whnf st(infer st ctx c)) in
      (match h with
       | Rocq_tInd(i,_) ->
         let actual=unstring(snd i.MC.Kernames.inductive_mind) in
         if not(String.starts_with ~prefix:(name^"@") actual) then E.reject "projection structure name mismatch";
         app (project st ctx k c) (List.map(annotate st ctx)rest)
       | _->E.reject "projection scrutinee is not an inductive")
  | Rocq_tApp(f,xs) -> app (annotate st ctx f) (List.map(annotate st ctx)xs)
  | Rocq_tProj(p,c) -> Rocq_tProj(p,annotate st ctx c)
  | Rocq_tCase(ci,p,c,bs) ->
      let c=annotate st ctx c in
      let h,args=deapp(whnf st(infer st ctx c)) in
      let i,u=match h with Rocq_tInd(i,u)->i,u | _->E.error "case scrutinee is not inductive" in
      if i<>ci.B.ci_ind then E.error "case inductive mismatch";
      let m,d=idecl st i in let pars=take(int m.Env.ind_npars)args in
      let idx=List.map(fun d->{d with T.decl_type=inst u d.T.decl_type}) (List.rev d.Env.ind_indices) in
      let pctx,ids=telescope st ctx pars idx in let ni=List.length ids in
      let selfty=app(Rocq_tInd(i,u))(List.map(lift ni)pars @ vars ni ni) in
      let self=Env.vass { (binder []) with B.binder_relevance=d.Env.ind_relevance } selfty in
      let preturn=annotate st (self::pctx) p.preturn in
      let p={p with pparams=pars;preturn} in
      let bs=List.map2(fun cd b->
        let ds=List.map(fun d->{d with T.decl_type=inst u d.T.decl_type}) (List.rev cd.Env.cstr_args) in
        let bctx,_=telescope st ctx pars ds in
        {b with bbody=annotate st bctx b.bbody}) d.Env.ind_ctors bs in
      let result=infer st ctx (Rocq_tCase(ci,p,c,bs)) in
      let ci={ci with B.ci_relevance=relevance(sort st ctx result)} in
      Rocq_tCase(ci,p,c,bs)
  | Rocq_tFix(ds,i) ->
      let ds=List.map(fun d -> let ty=annotate st ctx d.T.dtype in
        {d with T.dtype=ty;dname=annotate_name st ctx d.T.dname ty})ds in
      let n=List.length ds in
      let fctx=List.rev_map(fun d->Env.vass d.T.dname (lift(n-1)d.T.dtype))ds @ ctx in
      Rocq_tFix(List.map(fun d->{d with T.dbody=annotate st fctx d.T.dbody})ds,i)
  | _ -> t
and project st ctx k c =
  let h,args=deapp(whnf st(infer st ctx c)) in
  let i,u=match h with Rocq_tInd(i,u)->i,u | _->E.error "cannot expose projection type" in
  if i.MC.Kernames.inductive_mind=kn Quotient_template.name 0 ||
     i.MC.Kernames.inductive_mind=kn Quotient_template.name 1 then
    E.reject "Quot has no source projection interface";
  let m,d=idecl st i in
  if d.Env.ind_indices<>[] then E.reject "projection of an indexed inductive";
  let cd=match d.Env.ind_ctors with [cd]->cd | _->E.reject "projection of a non-structure" in
  let fields=List.rev cd.Env.cstr_args in
  let nf=List.length fields in
  if k>=nf then E.reject "projection index out of range";
  let occurs j l a = not(MC.Ast.noccur_between(nat(l-1-j))(nat 1)a) in
  if S.is_sprop d.Env.ind_sort then begin
    if (List.nth fields k).T.decl_name.B.binder_relevance=B.Relevant then
      E.reject "data projection from a proposition";
    List.iteri(fun j field ->
      if j<k && field.T.decl_name.B.binder_relevance=B.Relevant &&
         List.exists(fun(l,d)->l>j && occurs j l d.T.decl_type)(List.mapi(fun l d->l,d)fields)
      then E.reject "proof projection follows a dependent data field")fields
  end;
  if k<List.length d.Env.ind_projs then
    Rocq_tProj({MC.Kernames.proj_ind=i;proj_npars=m.Env.ind_npars;proj_arg=nat k},c)
  else begin
    let pars=take(int m.Env.ind_npars)args in
    (* Ordinary proof structures and Type structures containing only proofs
       use elimination rather than primitive projections. Only earlier fields
       actually occurring in the result type need to be projected. *)
    let selfty=app(Rocq_tInd(i,u))pars in
    let selfname={(binder [])with B.binder_relevance=d.Env.ind_relevance} in
    let selfctx=Env.vass selfname selfty::ctx in
    let fieldtype=inst u (List.nth fields k).T.decl_type in
    let earlier=List.init k(fun j->
      if occurs j k fieldtype then project st selfctx j (rel 0)
      else Rocq_tSort S.Rocq_sSProp) in
    let preturn=subst(List.rev earlier @ List.rev(List.map(lift 1)pars))fieldtype in
    let p={puinst=u;pparams=pars;pcontext=[selfname];preturn;pinvert=Some []} in
    let b={bcontext=List.map(fun d->d.T.decl_name)cd.Env.cstr_args;bbody=rel(nf-1-k)} in
    let ci={B.ci_ind=i;ci_npar=m.Env.ind_npars;ci_relevance=(List.nth fields k).T.decl_name.B.binder_relevance} in
    annotate st ctx (Rocq_tCase(ci,p,c,[b]))
  end

let rec translate st env e =
  tick st;
  let tr=translate st env in
  match E.at st.source.exprs "expression" e with
  | E.Bound n -> rel n | E.Sort l -> Rocq_tSort(level st env l)
  | E.Const(n,us) -> reference st n (List.map(level st env)us)
  | E.App(f,x) -> app(tr f)[tr x]
  | E.Lam(n,a,b) -> Rocq_tLambda(binder n,tr a,tr b)
  | E.Pi(n,a,b) -> Rocq_tProd(binder n,tr a,tr b)
  | E.Let(n,a,v,b) -> Rocq_tLetIn(binder n,tr v,tr a,tr b)
  | E.Proj(n,k,c) ->
      let c=tr c in
      (* The instance is recovered when annotating projections; source [Proj]
         carries the structure name but no universe instance. *)
      Rocq_tApp(Rocq_tVar(string("projection:" ^ Yojson.Safe.to_string(E.name_json n) ^ ":" ^ string_of_int k)),[c])
  | E.Nat s ->
      let n=try int_of_string s with _->E.error "natural literal is too large" in
      if n<0 || n>100000 then E.error "natural literal is too large";
      let zero=reference st [E.Str "Nat";E.Str "zero"] [] and succ=reference st [E.Str "Nat";E.Str "succ"] [] in
      let rec loop acc n=if n=0 then acc else loop(app succ[acc])(n-1) in loop zero n
  | E.String _ -> E.error "string literals are not implemented by the direct importer"
and reference st n us =
  let s=symbol st n in
  if List.length(univs s)>12 then E.error "too many sort-polymorphic universes";
  if List.length us<>List.length(univs s) then E.reject "universe arity mismatch for %s" (E.show n);
  let mask=mask us and u=instance us in
  ensure st n mask;
  match s with
  | C _ | R _ -> Rocq_tConst(kn n mask,u)
  | I _ -> Rocq_tInd(ind(kn n mask),u)
  | K(i,k) -> Rocq_tConstruct(ind(kn i.E.iname mask),nat k,u)
  | Q q -> (match q.E.qkind with
      | E.QuotType->Rocq_tInd(ind(kn n mask),u)
      | E.QuotCtor->Rocq_tConstruct(ind(kn Quotient_template.name mask),nat 0,u)
      | E.QuotLift | E.QuotInd->Rocq_tConst(kn n mask,u))
and ensure st n mask =
  if Hashtbl.mem st.done_ (n,mask) then () else
  let s=symbol st n in
  match s with
  | K(i,_) -> ensure st i.E.iname mask
  | _ ->
    if Hashtbl.mem st.busy(n,mask) then begin
      (* The arity of an inductive and the type of a recursor are installed
         before their constructor/rule bodies are translated. *)
      if not(Hashtbl.mem st.globals(kn n mask)) then E.reject "cyclic dependency %s" (E.show n)
    end else begin
      Hashtbl.add st.busy(n,mask)();
      let env,uctx=universe_context (univs s) mask in
      (match s with
       | C c ->
         let ty=annotate st [] (translate st env c.E.ty) in
         if c.E.theorem && not(S.is_sprop(sort st [] ty)) then E.reject "theorem %s does not prove a proposition" (E.show c.E.name);
         let body=Option.map(fun e->annotate st [] (translate st env e))c.E.body in
         push st (kn n mask) (Env.ConstantDecl {Env.cst_type=ty;cst_body=body;
           cst_universes=uctx;cst_relevance=relevance(sort st [] ty)})
       | I i -> build_inductive st env uctx mask i
       | R(i,r) -> build_recursor st env uctx mask i r
       | Q q -> build_quotient st env uctx mask q
       | K _ -> assert false);
      Hashtbl.remove st.busy(n,mask);Hashtbl.replace st.done_(n,mask)()
    end
and build_quotient st env uctx mask q =
  let u=List.assoc(List.hd q.E.qunivs)env in
  let us=instance[u] and qi=ind(kn Quotient_template.name (if S.is_sprop u then 1 else 0)) in
  let canonical=match q.E.qkind with
    | E.QuotType ->
      let ty=annotate st [] (Quotient_template.arity u) in
      let params,_=products ty in
      let body={Env.ind_name=string "Quot";ind_indices=[];ind_sort=u;ind_type=ty;
        ind_kelim=U.IntoAny;ind_ctors=[];ind_projs=[];ind_relevance=relevance u} in
      let m={Env.ind_finite=B.BiFinite;ind_npars=nat 2;ind_params=List.rev params;
        ind_bodies=[body];ind_universes=uctx;ind_variance=None} in
      Hashtbl.add st.globals (kn q.E.qname mask) (Env.InductiveDecl m);
      let cty=annotate st [] (Quotient_template.constructor_type u qi us) in
      let ds,_=products cty in
      let ctor={Env.cstr_name=string "Quot.mk";cstr_args=List.rev(drop 2 ds);
        cstr_indices=[];cstr_type=cty;cstr_arity=nat 1} in
      push st (kn q.E.qname mask) (Env.InductiveDecl{m with Env.ind_bodies=[{body with Env.ind_ctors=[ctor]}]});
      Rocq_tInd(qi,us)
    | E.QuotCtor ->
      ignore(reference st Quotient_template.name [u]);
      Rocq_tConstruct(qi,nat 0,us)
    | E.QuotLift | E.QuotInd ->
      ignore(reference st Quotient_template.name [u]);
      let ty,body=match q.E.qkind with
        | E.QuotLift ->
          let v=List.assoc(List.nth q.E.qunivs 1)env in
          let eq=reference st [E.Str "Eq"] [v] in
          let ty=annotate st [] (Quotient_template.lift_type u v eq qi us) in
          ty,Quotient_template.lift_body u qi us ty
        | _ ->
          let ty=annotate st [] (Quotient_template.ind_type u qi us) in
          ty,Quotient_template.ind_body u qi us ty in
      let body=annotate st [] body in
      push st (kn q.E.qname mask) (Env.ConstantDecl{Env.cst_type=ty;cst_body=Some body;
        cst_universes=uctx;cst_relevance=relevance(sort st [] ty)});
      Rocq_tConst(kn q.E.qname mask,instance(List.map snd env)) in
  (* The input cannot replace a fixed primitive's signature by an arbitrary
     well-formed type. The checker checks the canonical primitive at the
     exported type, in a namespace inaccessible to source constants. *)
  let claimed=annotate st [] (translate st env q.E.qty) in
  let certificate=MC.Kernames.MPfile[string "LeanDirectQuotSignatures"],snd(kn q.E.qname mask) in
  push st certificate (Env.ConstantDecl{Env.cst_type=claimed;cst_body=Some canonical;
    cst_universes=uctx;cst_relevance=relevance(sort st [] claimed)})
and build_inductive st env uctx mask i =
  let ty=annotate st [] (translate st env i.E.ity) in
  let ds,result=products ty in
  if List.length ds<>i.E.nparams+i.E.nindices then E.reject "inductive telescope length mismatch";
  let sort_of=sort in
  let sort=match result with Rocq_tSort s->s | _->E.reject "inductive arity does not end in a sort" in
  let params=take i.E.nparams ds and indices=drop i.E.nparams ds in
  let body={Env.ind_name=string(E.show i.E.iname);ind_indices=List.rev indices;
    ind_sort=sort;ind_type=ty;ind_kelim=U.IntoSProp;ind_ctors=[];ind_projs=[];
    ind_relevance=relevance sort} in
  let m={Env.ind_finite=(if i.E.recursive then B.Finite else B.BiFinite);
    ind_npars=nat i.E.nparams;ind_params=List.rev params;ind_bodies=[body];
    ind_universes=uctx;ind_variance=None} in
  let k=kn i.E.iname mask in
  Hashtbl.add st.globals k (Env.InductiveDecl m);
  let ctors=List.map(fun c->
    let cty=annotate st [] (translate st env c.E.cty) in
    (* Lean may give a constructor's parameters different binder names, and
       types only definitionally equal to the inductive arity's (055: `id Type`
       for `Type`). Template readback uses one shared parameter context, so the
       constructor takes the arity's binders. When the types differ, the checker
       checks `fun (ps : ctor types) => p_n` at `forall (ps : arity types), P_n`,
       whose binder domains must be convertible. *)
    let rec rename ps t = match ps,t with
      | [],t -> t
      | p::ps,Rocq_tProd(_,_,b) -> Rocq_tProd(p.T.decl_name,p.T.decl_type,rename ps b)
      | _ -> E.error "constructor parameter telescope mismatch" in
    let cparams=take i.E.nparams (fst(products cty)) in
    if List.length cparams<>i.E.nparams then E.reject "constructor parameter telescope mismatch";
    if List.exists2(fun p c->p.T.decl_type<>c.T.decl_type) params cparams then begin
      let last=List.nth params (i.E.nparams-1) in
      let claimed=annotate st [] (prods params (lift 1 last.T.decl_type)) in
      let body=annotate st [] (lambdas(List.map2(fun p c->{c with T.decl_name=p.T.decl_name})params cparams)(rel 0)) in
      push st (MC.Kernames.MPfile[string "LeanDirectCtorParams"],snd(kn c.E.cname mask))
        (Env.ConstantDecl{Env.cst_type=claimed;cst_body=Some body;
          cst_universes=uctx;cst_relevance=relevance(sort_of st [] claimed)})
    end;
    let cty=rename params cty in
    let cds,result=products cty in let fields=drop i.E.nparams cds in
    if List.length fields<>c.E.nfields then E.reject "constructor field count mismatch";
    let h,args=deapp result in
    (match h with Rocq_tInd(j,_) when j=ind k -> () | _->E.reject "constructor result is not its inductive");
    {Env.cstr_name=string(E.show c.E.cname);cstr_args=List.rev fields;
     cstr_indices=drop i.E.nparams args;cstr_type=cty;cstr_arity=nat c.E.nfields})i.E.ctors in
  let covered cd =
    List.mapi(fun j d-> j,d)cd.Env.cstr_args |> List.for_all(fun(j,d)->
      d.T.decl_name.B.binder_relevance=B.Irrelevant ||
      List.exists((=)(rel j)) cd.Env.cstr_indices) in
  let kelim=if not(S.is_sprop sort) || (List.length ctors<=1 && List.for_all covered ctors)
    then U.IntoAny else U.IntoSProp in
  let projs=match ctors with
    | [c] when indices=[] && not i.E.recursive &&
       (not(S.is_sprop sort) || List.for_all(fun d->d.T.decl_name.B.binder_relevance=B.Irrelevant)c.Env.cstr_args) ->
       (* Type records containing only proofs have no eta in this kernel. *)
       if c.Env.cstr_args<>[] && not(S.is_sprop sort) &&
          List.for_all(fun d->d.T.decl_name.B.binder_relevance=B.Irrelevant)c.Env.cstr_args then [] else
       (* Projection types live under the parameters and the record itself,
          earlier fields being its projections. *)
       let proj j=Rocq_tProj({MC.Kernames.proj_ind=ind k;proj_npars=nat i.E.nparams;proj_arg=nat j},rel 0) in
       List.mapi(fun j d->{Env.proj_name=(match d.T.decl_name.B.binder_name with
         | B.Rocq_nNamed n->n | _->string("field"^string_of_int j));
         proj_relevance=d.T.decl_name.B.binder_relevance;
         proj_type=subst(List.rev(List.init j proj))(MC.Ast.lift(nat 1)(nat j)d.T.decl_type)}) (List.rev c.Env.cstr_args)
    | _ -> [] in
  let body={body with Env.ind_ctors=ctors;ind_kelim=kelim;ind_projs=projs} in
  push st k (Env.InductiveDecl{m with Env.ind_bodies=[body]});
  List.iter(fun c->Hashtbl.replace st.done_(c.E.cname,mask)())i.E.ctors
and build_recursor st env uctx mask i r =
  if r.E.nmotives<>1 || r.E.nparams<>i.E.nparams || r.E.nindices<>i.E.nindices ||
     r.E.nminors<>List.length i.E.ctors || List.length r.E.rules<>List.length i.E.ctors
  then E.reject "inconsistent recursor metadata for %s" (E.show r.E.rname);
  let ius=List.map(fun n->match List.assoc_opt n env with Some u->u
    | None->E.error "missing recursor inductive universe")i.E.iunivs in
  let it=reference st i.E.iname ius in
  let ii,iu=match it with Rocq_tInd(j,u)->j,u | _->assert false in
  let m,d=idecl st ii in
  let ty=annotate st [] (translate st env r.E.rty) in
  let ds,_=products ty in let total=List.length ds in
  let prefix=r.E.nparams+1+r.E.nminors in
  if total<>prefix+r.E.nindices+1 then E.error "recursor telescope length mismatch";
  let k=kn r.E.rname mask in
  Hashtbl.add st.globals k (Env.ConstantDecl{Env.cst_type=ty;cst_body=None;cst_universes=uctx;
    cst_relevance=relevance(sort st [] ty)});
  let pars=vars r.E.nparams total in
  let motive=rel(total-1-r.E.nparams) in
  let ni=r.E.nindices in
  let p={puinst=iu;pparams=pars;
    pcontext={(binder [])with B.binder_relevance=d.Env.ind_relevance} ::
      List.map(fun d->d.T.decl_name)d.Env.ind_indices;
    preturn=app(lift(ni+1)motive)(vars ni (ni+1)@[rel 0]);pinvert=Some(vars ni (ni+1))} in
  let branches=List.map2(fun c cd ->
    let q=match List.filter(fun q->q.E.ctor=c.E.cname)r.E.rules with [q]->q
      | _->E.error "missing/duplicate recursor rule for %s"(E.show c.E.cname) in
    if q.E.nfields<>c.E.nfields then E.error "recursor rule field count mismatch";
    let nf=c.E.nfields in
    let rhs=translate st env q.E.rhs in
    {bcontext=List.map(fun d->d.T.decl_name)cd.Env.cstr_args;
     bbody=app rhs (List.map(lift nf)(vars prefix total) @ vars nf nf)})i.E.ctors d.Env.ind_ctors in
  let eta=match d.Env.ind_ctors,d.Env.ind_indices with
    | [cd],[] -> List.length d.Env.ind_projs=List.length cd.Env.cstr_args
    | _ -> false in
  let indexed_fields=match d.Env.ind_ctors,branches with
    | [cd],[_] when S.is_sprop d.Env.ind_sort &&
        List.for_all(fun x->x.T.decl_name.B.binder_relevance=B.Relevant)cd.Env.cstr_args &&
        List.sort compare cd.Env.cstr_indices = List.sort compare (vars (List.length cd.Env.cstr_args) (List.length cd.Env.cstr_args)) ->
      let nf=List.length cd.Env.cstr_args in
      let indices=List.init ni(fun j->rel(total-1-prefix-j)) in
      let fields=List.init nf(fun j ->
        let rec find k = function
          | []->None
          | t::ts->if t=rel(nf-1-j) then Some(List.nth indices k) else find(k+1)ts in
        find 0 cd.Env.cstr_indices) in
      if List.for_all Stdlib.Option.is_some fields then Some(List.map Stdlib.Option.get fields) else None
    | _->None in
  let body=if eta then begin
    let cd=List.hd d.Env.ind_ctors in let nf=List.length cd.Env.cstr_args in
    let projections=List.init nf(fun j->Rocq_tProj({MC.Kernames.proj_ind=ii;
      proj_npars=m.Env.ind_npars;proj_arg=nat j},rel 0)) in
    lambdas ds (subst(List.rev projections)(List.hd branches).bbody)
  end else if Stdlib.Option.is_some indexed_fields then
    (* When all fields of an indexed proposition are already supplied by
       its indices, the branch can be instantiated from those indices. The
       checker verifies its type, including equality of the constructor's
       computed indices and the actual indices and proof irrelevance. *)
    lambdas ds (subst(List.rev(Stdlib.Option.get indexed_fields))(List.hd branches).bbody)
  else
    lambdas ds (Rocq_tCase({B.ci_ind=ii;ci_npar=m.Env.ind_npars;ci_relevance=B.Relevant},p,rel 0,branches)) in
  (* Abstract only recursive references at the recursor's own instance. *)
  let own=instance(List.map snd env) in
  let rec abstract depth t = match t with
    | Rocq_tConst(k',u) when k'=k ->
      if u<>own then E.error "universe-changing recursive recursor call";
      rel depth
    | Rocq_tProd(n,a,b)->Rocq_tProd(n,abstract depth a,abstract(depth+1)b)
    | Rocq_tLambda(n,a,b)->Rocq_tLambda(n,abstract depth a,abstract(depth+1)b)
    | Rocq_tLetIn(n,v,a,b)->Rocq_tLetIn(n,abstract depth v,abstract depth a,abstract(depth+1)b)
    | Rocq_tApp(f,xs)->app(abstract depth f)(List.map(abstract depth)xs)
    | Rocq_tCase(ci,p,c,bs)->Rocq_tCase(ci,{p with pparams=List.map(abstract depth)p.pparams;
        preturn=abstract(depth+List.length p.pcontext)p.preturn},abstract depth c,
        List.map(fun b->{b with bbody=abstract(depth+List.length b.bcontext)b.bbody})bs)
    | Rocq_tProj(p,c)->Rocq_tProj(p,abstract depth c)
    | t->t in
  let body=if i.E.recursive then Rocq_tFix([{T.dname=binder r.E.rname;dtype=ty;
    dbody=abstract 0 (lift 1 body);rarg=nat(total-1)}],nat 0) else body in
  let body=annotate st [] body in
  push st k (Env.ConstantDecl{Env.cst_type=ty;cst_body=Some body;cst_universes=uctx;
    cst_relevance=relevance(sort st [] ty)})

let import source =
  let st={source;symbols=Hashtbl.create 127;globals=Hashtbl.create 127;
    busy=Hashtbl.create 127;done_=Hashtbl.create 127;declarations=[];steps=10000000} in
  List.iter(function E.Constant c->Hashtbl.add st.symbols c.E.name (C c)
    | E.Quotient q->Hashtbl.add st.symbols q.E.qname(Q q)
    | E.Inductive i->Hashtbl.add st.symbols i.E.iname(I i);
      List.iteri(fun j c->Hashtbl.add st.symbols c.E.cname(K(i,j)))i.E.ctors;
      List.iter(fun r->Hashtbl.add st.symbols r.E.rname(R(i,r)))i.E.recs)source.E.declarations;
  let initial n ns =
    if List.length ns>12 then E.error "too many sort-polymorphic universes";
    ensure st n 0 in
  List.iter(function E.Constant c->initial c.E.name c.E.univs
    | E.Quotient q->initial q.E.qname q.E.qunivs
    | E.Inductive i->initial i.E.iname i.E.iunivs;
      List.iter(fun r->initial r.E.rname r.E.runivs)i.E.recs)source.E.declarations;
  {Env.empty_global_env with Env.declarations=st.declarations}
