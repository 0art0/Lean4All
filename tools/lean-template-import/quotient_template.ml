(* The predeclared quotient interface from rocq-lean-import's Lean.v, built
   directly as Template syntax. Each supplied primitive signature is checked
   against these canonical definitions by the environment checker. *)
open Metalean_checker.Ast
open Template_util
module E = Lean_export
module B = MC.BasicAst
module S = MC.Universes.Sort
let name = [E.Str "Quot"]
let named s = binder [E.Str s]
let prod s a b = Rocq_tProd(named s,a,b)
let arity u =
  prod "α" (Rocq_tSort u)
    (prod "r" (prod "a" (rel 0) (prod "b" (rel 1) (Rocq_tSort S.Rocq_sSProp)))
      (Rocq_tSort u))
let constructor_type u qi us =
  let params,_=products(arity u) in
  prods params (prod "a" (rel 1) (app(Rocq_tInd(qi,us))[rel 2;rel 1]))
let lift_type u v eq qi us =
  let params,_=products(arity u) in
  let respect=prod "a" (rel 3) (prod "b" (rel 4)
    (prod "h" (app(rel 4)[rel 1;rel 0])
      (app eq [rel 4;app(rel 3)[rel 2];app(rel 3)[rel 1]]))) in
  prods params (prod "β" (Rocq_tSort v)
    (prod "f" (prod "a" (rel 2) (rel 1))
      (prod "respect" respect (prod "q" (app(Rocq_tInd(qi,us))[rel 4;rel 3]) (rel 3)))))
let ind_type u qi us =
  let params,_=products(arity u) in
  prods params
    (prod "β" (prod "q" (app(Rocq_tInd(qi,us))[rel 1;rel 0]) (Rocq_tSort S.Rocq_sSProp))
      (prod "mk" (prod "a" (rel 2)
        (app(rel 1)[app(Rocq_tConstruct(qi,nat 0,us))[rel 3;rel 2;rel 0]]))
        (prod "q" (app(Rocq_tInd(qi,us))[rel 3;rel 2]) (app(rel 2)[rel 0]))))
let case qi us pars selfrel preturn c body =
  Rocq_tCase({B.ci_ind=qi;ci_npar=nat 2;ci_relevance=B.Relevant},
    {puinst=us;pparams=pars;pcontext=[{(named "q")with B.binder_relevance=selfrel}];
     preturn;pinvert=Some []}, c,
    [{bcontext=[{(named "a")with B.binder_relevance=selfrel}];bbody=body}])
let lift_body u qi us ty =
  let ds,_=products ty in
  let pars=[rel 5;rel 4] in
  let body=if S.is_sprop u then
    (* Return a proof-valued representative before applying f. This is the
       nonuniform SProp translation used by the existing importer. *)
    app(rel 2)[case qi us pars B.Irrelevant (rel 6) (rel 0) (rel 0)]
  else case qi us pars B.Relevant (rel 4) (rel 0) (app(rel 3)[rel 0]) in
  lambdas ds body
let ind_body u qi us ty =
  let ds,_=products ty in
  lambdas ds (case qi us [rel 4;rel 3] (relevance u)
    (app(rel 3)[rel 0]) (rel 0) (app(rel 2)[rel 0]))
