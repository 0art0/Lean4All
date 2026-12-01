From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.Common Require Import StringLit.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference.
(* Distributed under the terms of the MIT license. *)
(** Direct Template conversion with recursive calls recorded by rocq-partial.
    No fuel, annotated syntax, or computational deep normalization is used.
    Structural comparison with finite surface probes is a total shortcut;
    all reduction and typed comparisons are recursive calls in the partial fixed point.
    [None] is a failed syntax/metadata/oracle query; divergence is represented
    separately by the domain of the partial fixed point. *)
From MetaRocq.SafeChecker Require Import TemplateConversion.
(* Multi-argument beta, see TemplateBetaSpine.v. *)
From MetaRocq.SafeChecker Require Import TemplateBetaSpine.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.Utils Require Import PartialFixpoint.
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

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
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
    the result of beta reduction is never fed back into this recursion.
    Matches and recursive blocks are accepted only when the probe accepts
    them: descending into them would relate bodies and branches up to
    conversion, and nothing types a match or passes the guard after its
    parts are converted (TO_REVIEW note 40).  The full comparison handles
    them. *)
Import T B.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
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
  | tProj pr c, tProj pr' c' => eqb pr pr' &&& template_partial_shortcut c c'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tStr n p x, tStr n' p' x' => eqb n n' &&& eqb p p' &&& template_partial_shortcut x x'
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
Definition p_compare_types
 (compare : E.context -> T.term -> sort -> T.term -> T.term -> action bool)
 Γ A B : action bool :=
 compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0) A B.

Section Algorithm.
Context (Σ : E.global_declarations) (universes : template_universe_comparison).
Fixpoint p_apply_type
 (head : E.context -> T.term -> action T.term) (Γ : E.context)
 (A : T.term) (args : list T.term) : action T.term :=
 match args with
 | [] => Some A
 | a :: args =>
   let* A' := head Γ A in
   match A' with
   | T.tProd _ _ B => p_apply_type head Γ (TemplateSyntaxSharing.shared_subst0 [a] B) args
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
 | T.tNat ind _ => template_nat_literal_type Σ ind
 | T.tStr n _ _ => Some (T.tInd n.(sn_string) [])
 | T.tRel k => option_map (fun d => TemplateSyntaxSharing.shared_lift (S k) 0 d.(B.decl_type)) (nth_error Γ k)
 | T.tSort s => Some (T.tSort (Sort.super s))
 | T.tCast _ _ A => Some A
 | T.tProd na A B =>
   let* sa := sort_of Γ A in
   let* sb := sort_of (E.vass na A :: Γ) B in
   Some (T.tSort (Sort.sort_of_product sa sb))
 | T.tLambda na A body =>
   action_map (T.tProd na A) (infer (E.vass na A :: Γ) body)
 | T.tLetIn na b A body =>
   action_map (TemplateSyntaxSharing.shared_subst0 [b]) (infer (E.vdef na b A :: Γ) body)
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
 (* Literals are typed by the primitive types the environment registers. *)
 | T.tInt _ => option_map (fun c => T.tConst c []) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_int63)
 | T.tFloat _ => option_map (fun c => T.tConst c []) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_float64)
 | T.tString _ => option_map (fun c => T.tConst c []) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_string)
 | T.tArray u _ _ A =>
   option_map (fun c => T.mkApps (T.tConst c [u]) [A]) universes.(template_retroknowledge).(MetaRocq.Common.Environment.Retroknowledge.retro_array)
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
         let reduct := TemplateSyntaxSharing.shared_subst0 values br.(T.bbody) in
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
       let result := TemplateSyntaxSharing.shared_lift (List.length fields) 0 result in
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
       let* same := template_masked_compare universes ind inst p.(T.puinst) in
       if same then
       let* br := nth_error brs k in
       let* cd := nth_error id.(E.ind_ctors) k in
       let* fields := template_fields_context ci.(ci_ind) p.(T.puinst) md cd p.(T.pparams) br.(T.bcontext) in
       let* values := template_context_values fields (skipn ci.(ci_npar) args) in
       reduce Γ (TemplateSyntaxSharing.shared_subst0 values br.(T.bbody))
       else None
       else None
     | T.tCoFix _ _ => None
     | _ => Some (T.tCase ci p c' brs)
     end
   end.

(** Lean's quotient eliminators. [Quot.lift] applied to at least six
    arguments (resp. [Quot.ind], five) reduces when its sixth (fifth)
    argument exposes a [Quot.mk] spine: the result applies the fourth
    argument to the matched element and the remaining arguments. As for a
    fixpoint, the relevance of the matched argument is read off the
    eliminator's declared type, and an irrelevant one blocks. *)
Definition template_quot_relevance (cb : E.constant_body) inst matched : option relevance :=
 option_map binder_relevance
   (template_telescope_binder matched (subst_instance inst cb.(E.cst_type))).

Definition p_quot_mk_spine (t : T.term) : option T.term :=
 let '(head,margs) := AstUtils.decompose_app t in
 match head,margs with
 | T.tConst mk _,[_; _; m3] =>
   match template_lookup Σ mk with
   | Some (E.ConstantDecl cb) =>
     match cb.(E.cst_quot) with Some MetaRocq.Common.Environment.QuotMk => Some m3 | _ => None end
   | _ => None end
 | _,_ => None end.

Definition p_quot_step Γ f (cb : E.constant_body) inst args matched : action T.term :=
 match nth_error args matched with
 | None => Some (T.mkApps f args)
 | Some arg =>
   let* relevance := template_quot_relevance cb inst matched in
   match relevance with
   | Irrelevant => Some (T.mkApps f args)
   | Relevant =>
     let* arg' := call_whnf Γ arg in
     let args' := firstn matched args ++ arg' :: skipn (S matched) args in
     match p_quot_mk_spine arg',nth_error args 3 with
     | Some m3,Some fn => call_whnf Γ (T.mkApps fn (m3 :: skipn (S matched) args))
     | _,_ => Some (T.mkApps f args') end
   end
 end.

(** Exposing a head and consuming its pending eliminations are separate
    operations, so their graph proofs compose without a common budget. *)
Definition p_application_step Γ f args : action T.term :=
 match f,args with
   | T.tLambda _ _ body,a::rest => call_whnf Γ (beta_spine a [] body rest)
   | T.tConst kn inst,_ =>
     if template_quot_registered universes kn then
     (match template_lookup Σ kn with
     | Some (E.ConstantDecl cb) =>
       match cb.(E.cst_quot) with
       | Some MetaRocq.Common.Environment.QuotLift => p_quot_step Γ f cb inst args 5
       | Some MetaRocq.Common.Environment.QuotInd => p_quot_step Γ f cb inst args 4
       | _ => Some (T.mkApps f args) end
     | _ => Some (T.mkApps f args) end : action T.term)
     else lift_option (Some (T.mkApps f args))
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
 | T.tNat ind value => call_whnf Γ (T.native_nat_constructor ind value)
 | T.tStr _ _ x => call_whnf Γ x
 | T.tCast t _ _ => call_whnf Γ t
 | T.tLetIn _ b _ body => call_whnf Γ (TemplateSyntaxSharing.shared_subst0 [b] body)
 | T.tRel k =>
   match nth_error Γ k with
   | Some d => match d.(B.decl_body) with
     | Some body => call_whnf Γ (TemplateSyntaxSharing.shared_lift (S k) 0 body)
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

End Algorithm.

(** Extraction point for the replay of completed weak-head answers. In Rocq
    it runs the reference step. The extracted checker may return an answer
    that an earlier completed run of the same reference step gave for the
    same declarations, universe comparison, context and term; see
    TemplateConversionWhnfReplay.v for the statements this relies on. *)
Definition whnf_share (Σ : E.global_declarations) (universes : template_universe_comparison)
 (Γ : E.context) (t : T.term)
 (reference : unit -> orec template_request template_response (option T.term)) :
 orec template_request template_response (option T.term) := reference tt.

Definition step Σ universes (q : template_request) :
 orec template_request template_response (template_response q) :=
 match q with
 | request_whnf Γ t => whnf_share Σ universes Γ t (fun _ => whnf_step Σ universes Γ t)
 | request_infer Γ t => p_infer_step Σ universes call_whnf sort_of infer Γ t
 | request_sort Γ A =>
   let* sortType := infer Γ A in let* sortHead := call_whnf Γ sortType in
   match sortHead with T.tSort s => Some s | _ => None end
 | request_compare _ _ _ _ _ | request_neutral _ _ _ => o_ret None
 end.
End TemplatePartial.
