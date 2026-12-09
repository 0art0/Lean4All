(* Distributed under the terms of the MIT license. *)
(** Closed comparison witnesses used by Lean's character constructors can hide
    a very large decision computation. A small structural proof checks the same
    proposition without evaluating its SProp witness. No axiom is introduced. *)
From Stdlib Require Import List NArith Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Universes BasicAst NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.Export Require Import ExportJsonTerm LeanAst LeanQuotient LeanTranslate.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope ires_scope.
Definition comparison_binder name := {| binder_name := nNamed name; binder_relevance := Relevant |}.

(** Zero universe arguments can be retained as numeric zero in a
    polymorphic declaration, or erased in the legacy specialization. *)
Definition comparison_zero_instance name source mask arity instance :=
 (Kername.eqb name (kn source mask) &&
  match instance with [] => true | _ => false end) ||
 (Kername.eqb name (kn source 0) && Nat.eqb (List.length instance) arity &&
  forallb (Universe.eqb zero_universe) instance).

Fixpoint comparison_number t : option (inductive * N) :=
 match t with
 | tNat ind n => Some (ind,NatLit.to_N n)
 | tConstruct ind 0 [] => Some (ind,0%N)
 | tApp (tConstruct ind 1 []) [n] =>
   match comparison_number n with
   | Some (other,value) => if eq_inductive ind other then Some (ind,N.succ value) else None
   | None => None end
 | tApp (tConst name instance) args =>
   let numbers := map comparison_number args in
   if comparison_zero_instance name [NStr "OfNat";NStr "ofNat"] 1 1 instance then
     match numbers with [_;Some point;_] => Some point | _ => None end
   else if comparison_zero_instance name [NStr "HPow";NStr "hPow"] 7 3 instance ||
           Kername.eqb name (kn [NStr "Nat";NStr "pow"] 0) then
     match List.rev numbers with
     | Some (other,b)::Some (ind,a)::_ =>
       if eq_inductive ind other then
         match NatLit.nat_op_checked NatLit.NatPow (NatLit.of_N a) (NatLit.of_N b) with
         | Some (NatLit.RNat value) => Some (ind,NatLit.to_N value) | _ => None end
       else None
     | _ => None end
   else None
 | _ => None
 end.

Definition comparison_le_add nat_ind le_ind le_universes addition n :=
 let nat_type := tInd nat_ind [] in
 let add a b := Ast.mkApps addition [a;b] in
 let le a b := Ast.mkApps (tInd le_ind le_universes) [a;b] in
 let binder := comparison_binder "addend" in
 let predicate := {|puinst := [];pparams := [];pcontext := [binder];
   preturn := le n (add n (tRel 0));pinvert := Some []|} in
 let branches :=
   [{|bcontext := [];bbody := Ast.mkApps (tConstruct le_ind 0 le_universes) [n]|};
    {|bcontext := [binder];bbody := Ast.mkApps (tConstruct le_ind 1 le_universes)
       [n;add n (tRel 0);Ast.mkApps (tRel 2) [tRel 0]]|}] in
 tFix [{|dname := comparison_binder "closedBoundProof";
         dtype := tProd binder nat_type (le n (add n (tRel 0)));
         dbody := tLambda binder nat_type
           (tCase {|ci_ind := nat_ind;ci_npar := 0;ci_relevance := Irrelevant|}
             predicate (tRel 0) branches);rarg := 0|}] 0.

Definition comparison_term_proof syms state proposition : M (option (term * istate)) :=
 if negb (Ast.closedn 0 proposition) then mret None else
 mlet proposition_sort := sort_of state.(st_globals) [] proposition in
 if negb (Sort.is_sprop proposition_sort) then mret None else
 mlet reduced := whnf state.(st_globals) proposition in
 match AstUtils.decompose_app reduced with
 | (tInd le_ind u,[a;b]) =>
   if negb (eq_inductive le_ind (ind (kn [NStr "Nat";NStr "le"] 0))) then mret None else
   mlet a := match comparison_number a with Some _ => mret a | None => whnf state.(st_globals) a end in
   mlet b := match comparison_number b with Some _ => mret b | None => whnf state.(st_globals) b end in
   match comparison_number a,comparison_number b with
   | Some (nat_ind,n),Some (other,m) =>
     if eq_inductive nat_ind other && (n <=? m)%N then
       mlet referenced := reference syms state [NStr "Nat";NStr "add"] [] in
       let '(addition,state) := referenced in
       let delta := tNat nat_ind (NatLit.of_N (m - n)) in
       let number := tNat nat_ind (NatLit.of_N n) in
       let proof := Ast.mkApps (comparison_le_add nat_ind le_ind u addition number) [delta] in
       let normalized := Ast.mkApps (tInd le_ind u)
         [number;tNat nat_ind (NatLit.of_N m)] in
       (* Check the source type outside the proof binding. In particular,
          arithmetic validation need not inspect a context containing a local
          proof fixpoint whose body is irrelevant to this data comparison. *)
       let point := tLetIn (comparison_binder "comparison") proof normalized (tRel 0) in
       let checked := tLetIn (comparison_binder "comparisonAtSource") point proposition (tRel 0) in
       mlet checked := annotate state.(st_globals) [] checked in
       mret (Some (checked,state))
     else mret None
   | _,_ => mret None
   end
 | _ => mret None
 end.

Definition comparison_proof syms state env proposition : M (option (term * istate)) :=
 mlet translated := translate state env proposition in
 let '(proposition,state) := translated in
 mlet proposed := comparison_term_proof syms state proposition in
 match proposed with
 | None => mret None
 | Some (proof,state) =>
   match env, ExportJsonTerm.print_term_file_checked proposition with
   | [], Some encoded =>
   let key := (MPfile ["LeanDirectStringComparisons"], encoded) in
   match KernameMap.find key state.(st_globals) with
   | Some (Env.ConstantDecl cb) =>
     match ExportJsonTerm.print_term_file_checked cb.(Env.cst_type) with
     | Some actual => if String.eqb actual encoded then
       mret (Some (tConst key [],state)) else mret (Some (proof,state))
     | None => mret (Some (proof,state)) end
   | Some _ => mret (Some (proof,state))
   | None =>
     let declaration := {| Env.cst_type := proposition; Env.cst_body := Some proof;
       Env.cst_universes := Monomorphic_ctx; Env.cst_relevance := Irrelevant;
       Env.cst_quot := None; Env.cst_height := definition_height state (Some proof); Env.cst_abbrev := false; Env.cst_opaque := false  |} in
     mret (Some (tConst key [],push state key (Env.ConstantDecl declaration)))
   end
   | _,_ => mret (Some (proof,state)) end
 end.

Lemma comparison_cache_key_exact left right encoded :
 ExportJsonTerm.print_term_file_checked left = Some encoded ->
 ExportJsonTerm.print_term_file_checked right = Some encoded -> left = right.
Proof.
 intros first second.
 apply ExportJsonTerm.parse_print_term_file_checked in first.
 apply ExportJsonTerm.parse_print_term_file_checked in second.
 congruence.
Qed.

Fixpoint comparison_spine e args :=
 match e with XApp f a => comparison_spine f (a::args) | _ => (e,args) end.
Definition comparison_candidate e :=
 match comparison_spine e [] with
 | (XConst [NStr name] [],[p;decision;witness]) =>
   if String.eqb name "of_decide_eq_true" then Some p else None
 | _ => None end.
Definition string_comparison_step syms (base : forall c, orec call cret (cret c))
 (c : call) : orec call cret (cret c) :=
 match c as c0 return orec call cret (cret c0) with
 | CTranslate state env e => match comparison_candidate e with
   | None => base (CTranslate state env e)
   | Some p => mlet proof := comparison_proof syms state env p in
     match proof with Some result => mret result | None => base (CTranslate state env e) end
   end
 | c0 => base c0 end.
