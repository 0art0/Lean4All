(* Distributed under the terms of the MIT license. *)
(** Direct Template conversion with recursive calls recorded by rocq-partial.
    No fuel, annotated syntax, or computational deep normalization is used.
    Structural comparison with finite surface probes is a total shortcut;
    all reduction and typed comparisons are recursive calls in the partial fixed point.
    [None] is a failed syntax/metadata/oracle query; divergence is represented
    separately by the domain of the partial fixed point. *)
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateSyntaxEquality PartialFixpoint.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From Stdlib Require Import ssreflect ssrbool.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Inductive template_request :=
| request_whnf (Γ : E.context) (t : T.term)
| request_infer (Γ : E.context) (t : T.term)
| request_sort (Γ : E.context) (t : T.term)
| request_compare (Γ : E.context) (A : T.term) (s : sort) (t u : T.term)
| request_neutral (Γ : E.context) (t u : T.term).
Definition template_response (q : template_request) : Type :=
 match q with
 | request_whnf _ _ | request_infer _ _ => option T.term
 | request_sort _ _ => option sort
 | _ => option bool
 end.

(** A total positive shortcut. One surface step is probed at each original
    syntax node; recursive calls visit only original subterms. In particular,
    the result of beta reduction is never fed back into this recursion. *)
Import T B.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Fixpoint template_partial_shortcut (x y : term) : bool :=
  if eqb_template_term x y then true else
  let surface :=
    match template_surface_step x, template_surface_step y with
    | Some x', Some y' =>
      eqb_template_term x' y || eqb_template_term x y' || eqb_template_term x' y'
    | Some x', None => eqb_template_term x' y
    | None, Some y' => eqb_template_term x y'
    | None, None => false
    end in
  if surface then true else
  match x, y with
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m &&& lazy_forallb2 template_partial_shortcut xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' &&& template_partial_shortcut t t' &&& template_partial_shortcut A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut A A' &&& template_partial_shortcut B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut b b' &&& template_partial_shortcut A A' &&& template_partial_shortcut t t'
  | tApp f args, tApp f' args' =>
      template_partial_shortcut f f' &&& lazy_forallb2 template_partial_shortcut args args'
  | tConst c u, tConst c' u' => eqb c c' &&& eqb u u'
  | tInd i u, tInd i' u' => eqb i i' &&& eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' &&& eqb k k' &&& eqb u u'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' &&& lazy_forallb2 template_partial_shortcut p.(pparams) p'.(pparams) &&
      eqb p.(puinst) p'.(puinst) &&& lazy_forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) p.(pcontext) p'.(pcontext) &&
      template_partial_shortcut p.(preturn) p'.(preturn) &&&
      match p.(pinvert), p'.(pinvert) with
      | Some l, Some l' => lazy_forallb2 template_partial_shortcut l l'
      | None, None => true
      | _, _ => false
      end &&& template_partial_shortcut c c' &&
      lazy_forallb2 (fun b b' => lazy_forallb2 (fun a b => eqb a.(binder_relevance) b.(binder_relevance)) b.(bcontext) b'.(bcontext) &&
        template_partial_shortcut b.(bbody) b'.(bbody)) brs brs'
  | tProj pr c, tProj pr' c' => eqb pr pr' &&& template_partial_shortcut c c'
  | tFix ds n, tFix ds' n'
  | tCoFix ds n, tCoFix ds' n' =>
      eqb n n' &&& lazy_forallb2 (fun d d' =>
        template_partial_shortcut d.(dtype) d'.(dtype) &&& template_partial_shortcut d.(dbody) d'.(dbody) &&
        eqb d.(rarg) d'.(rarg) &&& eqb d.(dname).(binder_relevance) d'.(dname).(binder_relevance)) ds ds'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' &&& lazy_forallb2 template_partial_shortcut xs xs' &&
      template_partial_shortcut d d' &&& template_partial_shortcut A A'
  | _, _ => false
  end.

Module TemplatePartial.
Definition action X := orec template_request template_response (option X).
Definition lift_option {X} (x : option X) : action X := o_ret x.
Local Coercion lift_option : option >-> action.

Definition action_bind {X Y} (a : action X) (k : X -> action Y) : action Y :=
 orec_bind a (fun x => match x with Some x => k x | None => o_ret None end).
Definition action_map {X Y} (f : X -> Y) (a : action X) : action Y :=
 action_bind a (fun x => o_ret (Some (f x))).
Definition action_and (a : action bool) (k : unit -> action bool) : action bool :=
 action_bind a (fun b => if b then k tt else o_ret (Some false)).
Local Notation "x &&? y" := (action_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (action_bind a (fun x => b)) (at level 10, x pattern, a at level 100, b at level 200).
Definition call_whnf Γ t : action T.term := o_rec (request_whnf Γ t) o_ret.
Definition infer Γ t : action T.term := o_rec (request_infer Γ t) o_ret.
Definition sort_of Γ t : action sort := o_rec (request_sort Γ t) o_ret.
Definition compare Γ A s t u : action bool := o_rec (request_compare Γ A s t u) o_ret.
Definition neutral Γ t u : action bool := o_rec (request_neutral Γ t u) o_ret.
(** Only the total shortcut runs before proof irrelevance. *)
Definition syntax t u : action bool := o_ret (Some (template_partial_shortcut t u)).
(** Structural walks sequence recursive calls and stop at the first rejection. *)
Fixpoint p_compare_list {X : Type} (compare : X -> X -> action bool) (xs ys : list X) : action bool :=
 match xs,ys with
 | [],[] => o_ret (Some true)
 | x::xs,y::ys => compare x y &&? p_compare_list compare xs ys
 | _,_ => o_ret (Some false) end.

Definition p_compare_block
 (compare_type : T.term -> T.term -> action bool)
 (compare_body : B.def T.term -> T.term -> T.term -> action bool)
 (ds es : B.mfixpoint T.term) : action bool :=
 p_compare_list (fun d e =>
   if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance) then
     compare_type d.(B.dtype) e.(B.dtype) else o_ret (Some false)) ds es &&?
 p_compare_list (fun d e => compare_body d d.(B.dbody) e.(B.dbody)) ds es.

Definition p_compare_types
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 Γ A B : action bool :=
 compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B.

Definition p_compare_recursive_block
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 Γ (ds es : B.mfixpoint T.term) : action bool :=
 let bodyΓ := template_fix_context ds ++ Γ in
 p_compare_block (p_compare_types compare Γ)
   (fun d => compare bodyΓ (T.lift (List.length ds) 0 d.(B.dtype))
     (template_relevance_sort d.(B.dname).(binder_relevance))) ds es.

Fixpoint p_compare_telescope
 (compare : T.term -> sort -> T.term -> T.term -> action bool)
 (values : list T.term) (tel : E.context) (xs ys : list T.term) : action bool :=
 match tel with
 | [] => match xs,ys with [],[] => o_ret (Some true) | _,_ => o_ret (Some false) end
 | d :: tel =>
   match d.(B.decl_body) with
   | Some body => p_compare_telescope compare (T.subst0 values body :: values) tel xs ys
   | None =>
     match xs,ys with
     | x :: xs,y :: ys =>
       compare (T.subst values 0 d.(B.decl_type))
         (template_relevance_sort d.(B.decl_name).(binder_relevance)) x y &&?
       p_compare_telescope compare (x :: values) tel xs ys
     | _,_ => o_ret (Some false)
     end
   end
 end.

Definition p_compare_typed
 (infer : E.context -> T.term -> action T.term)
 (sort_of : E.context -> T.term -> action sort)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 Γ t u : action bool :=
 let* equal := syntax t u in if equal then o_ret (Some true) else
 let* A := infer Γ t in let* s := sort_of Γ A in let* B := infer Γ u in
 compare Γ (T.tSort s) (Sort.super s) A B &&? compare Γ A s t u.

Section Algorithm.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
(** Type-directed comparison: function eta precedes subject reduction; record
    eta walks the declared constructor telescope after exposing the subjects. *)
Definition p_compare_step
 (head : E.context -> T.term -> action T.term)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 (neutral : E.context -> T.term -> T.term -> action bool)
 (Γ : E.context) (A : T.term) (s : sort) (t u : T.term) : action bool :=
   let* A' := head Γ A in
   match A' with
   | T.tProd na dom cod =>

     let Γ' := E.vass na dom :: Γ in
     compare Γ' cod s
       (T.mkApps (T.lift 1 0 t) [T.tRel 0]) (T.mkApps (T.lift 1 0 u) [T.tRel 0])
   | _ =>
     let* t' := head Γ t in let* u' := head Γ u in
     let '(head,args) := AstUtils.decompose_app A' in
     let compare_heads := fun _ =>
       match t',u' with
       | T.tSort x,T.tSort y => universes.(template_sort_compare) x y
       | T.tProd na dom cod,T.tProd na' dom' cod' =>
         if eqb na.(binder_relevance) na'.(binder_relevance) then
           p_compare_types compare Γ dom dom' &&?
           p_compare_types compare (E.vass na dom :: Γ) cod cod'
         else o_ret (Some false)
       | _,_ => neutral Γ t' u'
       end in
     match head with
     | T.tInd ind inst =>
       let* (md,id) := template_inductive Σ ind in
       if template_eta_record id then

         let* cd := nth_error id.(E.ind_ctors) 0 in
         let projections := template_record_projections ind md.(E.ind_npars) id.(E.ind_projs) in
         p_compare_telescope (compare Γ) [] (template_constructor_telescope ind inst md cd)
           (args ++ projections t') (args ++ projections u')
       else compare_heads tt
     | T.tSort _ => compare_heads tt
     | T.tRel _ | T.tConst _ _ | T.tApp _ _ | T.tCase _ _ _ _ | T.tProj _ _
     | T.tFix _ _ => compare_heads tt
     | _ => None
     end
   end.

Fixpoint p_apply_type
 (head : E.context -> T.term -> action T.term) (Γ : E.context)
 (A : T.term) (args : list T.term) : action T.term :=
 match args with
 | [] => Some A
 | a :: args =>
   let* A' := head Γ A in
   match A' with
   | T.tProd _ _ B => p_apply_type head Γ (T.subst0 [a] B) args
   | _ => None
   end
 end.

(** Read only Template types. Ordinary cases without stored indices retain
    the constructor-view fallback of the reference reader. *)
Definition p_infer_step
 (head : E.context -> T.term -> action T.term)
 (sort_of : E.context -> T.term -> action sort)
 (infer : E.context -> T.term -> action T.term)
 (Γ : E.context) (t : T.term) : action T.term :=
 match t with
 | T.tRel k => option_map (fun d => T.lift (S k) 0 d.(B.decl_type)) (nth_error Γ k)
 | T.tSort s => Some (T.tSort (Sort.super s))
 | T.tCast _ _ A => Some A
 | T.tProd na A B =>
   let* sa := sort_of Γ A in
   let* sb := sort_of (E.vass na A :: Γ) B in
   Some (T.tSort (Sort.sort_of_product sa sb))
 | T.tLambda na A body =>
   action_map (T.tProd na A) (infer (E.vass na A :: Γ) body)
 | T.tLetIn na b A body =>
   action_map (T.subst0 [b]) (infer (E.vdef na b A :: Γ) body)
 | T.tApp f args =>
   let* A := infer Γ f in
   p_apply_type head Γ A args
 | T.tConst kn inst =>
   let* d := template_lookup Σ kn in
   match d with E.ConstantDecl cb => Some (subst_instance inst cb.(E.cst_type)) | _ => None end
 | T.tInd ind inst =>
   let* (_,id) := template_inductive Σ ind in Some (subst_instance inst id.(E.ind_type))
 | T.tConstruct ind k inst =>
   let* (md,cd) := template_constructor Σ ind k in Some (template_constructor_type ind inst md cd)
 | T.tCase ci p c _ =>

   match p.(T.pinvert) with
   | Some indices =>
     let* (md,id) := template_inductive Σ ci.(ci_ind) in
     template_motive_application ci md id p indices c
   | None =>
     let shown :=
       let* c' := head Γ c in
       let '(h,args) := AstUtils.decompose_app c' in
       match h with T.tConstruct ind k inst =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive Σ ind in
           let* cd := nth_error id.(E.ind_ctors) k in
           template_constructor_indices ind inst md cd
             (firstn ci.(ci_npar) args) (skipn ci.(ci_npar) args)
         else None
       | _ => None end in
     orec_bind shown (fun shown => match shown with
     | Some indices =>
       let* (md,id) := template_inductive Σ ci.(ci_ind) in
       template_motive_application ci md id p indices c
     | None =>
       let* C := infer Γ c in let* C' := head Γ C in
       let '(head,args) := AstUtils.decompose_app C' in
       match head with T.tInd ind _ =>
         if eqb ind ci.(ci_ind) then
           let* (md,id) := template_inductive Σ ind in
           template_motive_application ci md id p (skipn ci.(ci_npar) args) c
         else None
       | _ => None end
     end)
   end
 | T.tProj pr c =>
   let* C := infer Γ c in let* C' := head Γ C in
   let '(head,args) := AstUtils.decompose_app C' in
   match head with T.tInd ind inst =>
     if eqb ind pr.(proj_ind) then
       let* (md,id) := template_inductive Σ ind in
       let* pd := nth_error id.(E.ind_projs) pr.(proj_arg) in
       Some (template_projection_type inst pd c (firstn pr.(proj_npars) args))
     else None
   | _ => None end
 | T.tFix ds idx | T.tCoFix ds idx => option_map B.dtype (nth_error ds idx)
 | _ => None
 end.

(** Iota and SProp singleton reduction share the comparison fixed point:
    the singleton guard is a recursive typed comparison, not a separate search. *)
(** The singleton guard has already accepted. Materialize its projections
    and continue only when the reduct differs syntactically from the case. *)
Definition p_singleton_finish
 (reduce : E.context -> T.term -> action T.term)
 (Γ : E.context) ci (p : T.predicate T.term) c brs cd (br : T.branch T.term) fields : action T.term :=
 let t := T.tCase ci p c brs in
 let projections := template_make_projections ci p c (List.map B.decl_name cd.(E.cstr_args)) (List.length fields) fields in
         let* values := template_context_values fields (List.rev projections) in
         let reduct := T.subst0 values br.(T.bbody) in
         if eqb_template_term reduct t then lift_option (Some t) else reduce Γ reduct.

Definition p_case_step
 (reduce : E.context -> T.term -> action T.term)
 (sort_of : E.context -> T.term -> action sort)
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 (Γ : E.context) ci (p : T.predicate T.term) c brs : action T.term :=
 let t := T.tCase ci p c brs in
   let* (md,id) := template_inductive Σ ci.(ci_ind) in
   match id.(E.ind_relevance) with
   | Irrelevant =>
     match id.(E.ind_ctors),brs,id.(E.ind_kelim) with
     | [cd],[br],IntoAny =>

       let* indices := p.(T.pinvert) in
       let* result := template_motive_application ci md id p indices c in
       let* (fields,branchType) := template_branch_application ci md id p cd 0 br.(T.bcontext) in
       let branchΓ := fields ++ Γ in
       let result := T.lift (List.length fields) 0 result in
       let* guard := p_compare_types compare branchΓ result branchType in
       if template_constructor_fields_are_proofs cd && guard then
         p_singleton_finish reduce Γ ci p c brs cd br fields
       else Some t
     | _,_,_ => Some t
     end
   | Relevant =>
     let* c' := reduce Γ c in
     let '(head,args) := AstUtils.decompose_app c' in
     match head with
     | T.tConstruct ind k inst =>
       if eqb ind ci.(ci_ind) then
       let* same := universes.(template_instance_compare) inst p.(T.puinst) in
       if same then
       let* br := nth_error brs k in
       let* cd := nth_error id.(E.ind_ctors) k in
       let* fields := template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) in
       let* values := template_context_values fields (skipn ci.(ci_npar) args) in
       reduce Γ (T.subst0 values br.(T.bbody))
       else None
       else None
     | T.tCoFix _ _ => None
     | _ => Some (T.tCase ci p c' brs)
     end
   end.

(** Exposing a head and consuming its pending eliminations are separate
    operations, so their graph proofs compose without a common budget. *)
Definition p_application_step Γ f args : action T.term :=
 match f,args with
   | T.tLambda _ _ body,a::rest => call_whnf Γ (T.mkApps (T.subst0 [a] body) rest)
   | T.tFix ds idx,_ =>
     let* (rarg,body) := template_unfold false ds idx in
     match nth_error args rarg with
     | None => Some (T.mkApps f args)
     | Some arg =>
       let* relevance := template_fix_relevance ds idx in
       match relevance with
       | Irrelevant => Some (T.mkApps f args)
       | Relevant =>
         let* arg' := call_whnf Γ arg in
         let '(head,_) := AstUtils.decompose_app arg' in
         let args' := firstn rarg args ++ arg' :: skipn (S rarg) args in
         match head with
         | T.tConstruct _ _ _ => call_whnf Γ (T.mkApps body args')
         | _ => Some (T.mkApps f args') end
       end
     end
   | _,_ => Some (T.mkApps f args)
   end.

Definition p_projection_step Γ pr c' : action T.term :=
 let '(head,args) := AstUtils.decompose_app c' in
   match head with
   | T.tConstruct ind _ _ =>
     if eqb ind pr.(proj_ind) then
       let* field := nth_error args (pr.(proj_npars) + pr.(proj_arg)) in call_whnf Γ field
     else None
   | T.tCoFix ds idx =>
     let* (_,body) := template_unfold true ds idx in
     call_whnf Γ (T.tProj pr (T.mkApps body args))
   | _ => Some (T.tProj pr c') end.

Definition whnf_step Γ t : action T.term :=
 match t with
 | T.tCast t _ _ => call_whnf Γ t
 | T.tLetIn _ b _ body => call_whnf Γ (T.subst0 [b] body)
 | T.tRel k =>
   match nth_error Γ k with
   | Some d => match d.(B.decl_body) with
     | Some body => call_whnf Γ (T.lift (S k) 0 body)
     | None => Some t end
   | None => None end
 | T.tConst kn inst =>
   let* d := template_lookup Σ kn in
   match d with
   | E.ConstantDecl cb => match cb.(E.cst_body) with
     | Some body => call_whnf Γ (subst_instance inst body)
     | None => Some t end
   | _ => None end
 | T.tApp f args =>
   let* f' := call_whnf Γ f in
   let '(f',prefix) := AstUtils.decompose_app f' in
   let args := prefix ++ args in
   p_application_step Γ f' args
 | T.tCase ci p c brs =>
   p_case_step (call_whnf) (sort_of) compare Γ ci p c brs
 | T.tProj pr c =>
   let* c' := call_whnf Γ c in
   p_projection_step Γ pr c'
 | _ => Some t
 end.

Definition neutral_step Γ t u : action bool :=
 let* equal := syntax t u in if equal then o_ret (Some true) else
 let compare_typed := p_compare_typed infer sort_of compare in
   match t,u return action bool with
   | T.tRel k,T.tRel l => Some (Nat.eqb k l)
   | T.tConst c inst,T.tConst c' inst' =>
     if eqb c c' then lift_option (universes.(template_instance_compare) inst inst') else o_ret (Some false)
   | T.tInd i inst,T.tInd j inst' =>
     if eqb i j then lift_option (universes.(template_instance_compare) inst inst') else o_ret (Some false)
   | T.tConstruct i k inst,T.tConstruct j l inst' =>
     if eqb i j && Nat.eqb k l then lift_option (universes.(template_instance_compare) inst inst') else o_ret (Some false)
   | T.tApp f xs,T.tApp g ys =>
     neutral Γ f g &&?
     (let* ftype := infer Γ f in
      let fix arguments ftype xs ys := match xs,ys with
       | [],[] => o_ret (Some true)
       | x::xs,y::ys =>
         let* ty := call_whnf Γ ftype in
         match ty with T.tProd na dom cod =>
           compare Γ dom (template_relevance_sort na.(binder_relevance)) x y &&?
           arguments (T.subst0 [x] cod) xs ys
         | _ => None end
       | _,_ => o_ret (Some false) end in arguments ftype xs ys)
   | T.tProj pr c,T.tProj pr' c' =>
     if eqb pr pr' then neutral Γ c c' else o_ret (Some false)
   | T.tCase ci p c brs,T.tCase ci' p' c' brs' =>
     if eqb ci ci' then
       let* (md,id) := template_inductive Σ ci.(ci_ind) in
       match p.(T.pinvert),p'.(T.pinvert) with
       | Some indices,Some indices' =>

         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         p_compare_telescope (compare Γ) []
           (template_inductive_telescope p.(T.puinst) md id)
           (p.(T.pparams) ++ indices) (p'.(T.pparams) ++ indices') &&?
         compare Γ (T.mkApps (T.tInd ci.(ci_ind) p.(T.puinst)) (p.(T.pparams) ++ indices))
           (subst_instance p.(T.puinst) id.(E.ind_sort)) c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          p_compare_types compare (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => o_ret (Some true)
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,result) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
               x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => o_ret (Some false) end in branches 0 brs brs'))
       | _,_ =>

         universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst) &&?
         p_compare_list (compare_typed Γ) p.(T.pparams) p'.(T.pparams) &&?
         compare_typed Γ c c' &&?
         (let* predctx := template_predicate_context ci md id p in
          compare_typed (predctx ++ Γ) p.(T.preturn) p'.(T.preturn) &&?
          (let fix branches k xs ys := match xs,ys with
           | [],[] => o_ret (Some true)
           | x::xs,y::ys =>
             let* cd := nth_error id.(E.ind_ctors) k in
             let* (fields,_) := template_branch_application ci md id p cd k x.(T.bcontext) in
             let* _ := template_context_names y.(T.bcontext) fields in
             compare_typed (fields ++ Γ) x.(T.bbody) y.(T.bbody) &&? branches (S k) xs ys
           | _,_ => o_ret (Some false) end in branches 0 brs brs'))
       end
     else o_ret (Some false)
   | T.tFix ds k,T.tFix es l | T.tCoFix ds k,T.tCoFix es l =>
     if Nat.eqb k l then p_compare_recursive_block compare Γ ds es
     else o_ret (Some false)
   | T.tLambda _ _ _,_ | _,T.tLambda _ _ _
   | T.tCast _ _ _,_ | _,T.tCast _ _ _
   | T.tLetIn _ _ _ _,_ | _,T.tLetIn _ _ _ _
   | T.tEvar _ _,_ | _,T.tEvar _ _
   | T.tVar _,_ | _,T.tVar _
   | T.tInt _,_ | _,T.tInt _ | T.tFloat _,_ | _,T.tFloat _
   | T.tString _,_ | _,T.tString _ | T.tArray _ _ _ _,_ | _,T.tArray _ _ _ _ => None
   | _,_ => o_ret (Some false)
   end.

End Algorithm.

Definition step Σ universes (q : template_request) :
 orec template_request template_response (template_response q) :=
 match q with
 | request_whnf Γ t => whnf_step Σ universes Γ t
 | request_infer Γ t => p_infer_step Σ call_whnf sort_of infer Γ t
 | request_sort Γ A =>
   let* sortType := infer Γ A in let* sortHead := call_whnf Γ sortType in
   match sortHead with T.tSort s => Some s | _ => None end
 | request_compare Γ A s t u =>
   let* equal := syntax t u in
   if equal then o_ret (Some true) else if Sort.is_sprop s then o_ret (Some true) else
   p_compare_step Σ universes call_whnf compare neutral Γ A s t u
 | request_neutral Γ t u => neutral_step Σ universes Γ t u
 end.
End TemplatePartial.

Definition template_partial_run Σ universes q :=
 computational_pfix (TemplatePartial.step Σ universes) q.
Definition isconv_template_partial Σ universes Γ A s t u : partial (option bool) :=
 template_partial_run Σ universes (request_compare Γ A s t u).

Lemma template_partial_run_graph Σ universes q
 (h : defined (template_partial_run Σ universes q)) :
 graph (TemplatePartial.step Σ universes) q (value (template_partial_run Σ universes q) h).
Proof. apply computational_pfix_graph. Qed.

Lemma template_partial_graph_value Σ universes q result :
 graph (TemplatePartial.step Σ universes) q result ->
 template_partial_run Σ universes q ↦ result.
Proof.
 intro hg. split.
 - exists result. exact hg.
 - intro h. eapply graph_functional.
   + exact (template_partial_run_graph Σ universes q h).
   + exact hg.
Qed.

(** Infer a bare Template type and sort, then compare at that type. As for
    the typed entry point, the right term is assumed to have the same type. *)
Definition infer_template_conversion_partial Σ universes Γ t u : partial (option bool) :=
 p_bind (template_partial_run Σ universes (request_infer Γ t)) (fun inferred =>
   match inferred with
   | None => p_ret None
   | Some A =>
     p_bind (template_partial_run Σ universes (request_sort Γ A)) (fun sorted =>
       match sorted with
       | None => p_ret None
       | Some s => isconv_template_partial Σ universes Γ A s t u
       end)
   end).
