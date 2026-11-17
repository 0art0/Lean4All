From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
(* Distributed under the terms of the MIT license. *)
(** Direct Template comparison with separate contexts and assigned types.
    Reduction, inference and binder descent preserve each operand's context.
    All semantic recursion uses rocq-partial; no fuel or PCUIC annotation
    reconstruction is used. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Inductive template_split_request :=
| split_local (q : template_request)
| split_compare (Γ : E.context) (A : T.term) (s : sort)
    (Δ : E.context) (B : T.term) (r : sort) (t u : T.term)
| split_neutral (Γ Δ : E.context) (t u : T.term).
Definition template_split_response q : Type :=
 match q with
 | split_local q => template_response q
 | _ => option bool
 end.

(** Head reduction and inference retain their local contexts. In particular,
    a singleton guard becomes a diagonal comparison in that local context. *)
Fixpoint template_split_import {X} (tree : orec template_request template_response X) :
 orec template_split_request template_split_response X :=
 match tree with
 | o_ret x => o_ret x
 | o_grd P k => o_grd P (fun p => template_split_import (k p))
 | o_rec q k =>
   match q as q return (template_response q -> orec template_request template_response X) ->
     orec template_split_request template_split_response X with
   | request_compare Γ A s t u => fun k =>
       o_rec (split_compare Γ A s Γ A s t u) (fun x => template_split_import (k x))
   | request_neutral Γ t u => fun k =>
       o_rec (split_neutral Γ Γ t u) (fun x => template_split_import (k x))
   | q => fun k => o_rec (split_local q) (fun x => template_split_import (k x))
   end k
 end.

Module TemplateSplit.
Definition action X := orec template_split_request template_split_response (option X).
Definition pure {X} (x : option X) : action X := o_ret x.
Definition bind {X Y} (a : action X) (k : X -> action Y) : action Y :=
 orec_bind a (fun x => match x with Some x => k x | None => o_ret None end).
Definition and_then (first : action bool) (next : unit -> action bool) : action bool :=
 bind first (fun answer => if answer then next tt else o_ret (Some false)).
Local Notation "'let*' x ':=' a 'in' b" :=
 (bind a (fun x => b)) (at level 10, x pattern, a at level 100, b at level 200).
Definition head Γ t : action T.term := o_rec (split_local (request_whnf Γ t)) o_ret.
Definition infer Γ t : action T.term := o_rec (split_local (request_infer Γ t)) o_ret.
Definition sort_of Γ t : action sort := o_rec (split_local (request_sort Γ t)) o_ret.
Definition compare Γ A s Δ B r t u : action bool := o_rec (split_compare Γ A s Δ B r t u) o_ret.
Definition neutral Γ Δ t u : action bool := o_rec (split_neutral Γ Δ t u) o_ret.

Fixpoint arguments Γ Δ A B xs ys : action bool :=
 match xs,ys with
 | [],[] => o_ret (Some true)
 | x::xs,y::ys =>
   let* A' := head Γ A in let* B' := head Δ B in
   match A',B' with
   | T.tProd na dom cod,T.tProd nb dom' cod' =>
     if eqb na.(binder_relevance) nb.(binder_relevance) then
       and_then (compare Γ dom (template_relevance_sort na.(binder_relevance))
         Δ dom' (template_relevance_sort nb.(binder_relevance)) x y)
         (fun _ => arguments Γ Δ (TemplateSyntaxSharing.shared_subst0 [x] cod) (TemplateSyntaxSharing.shared_subst0 [y] cod') xs ys)
     else o_ret (Some false)
   | _,_ => o_ret None
   end
 | _,_ => o_ret (Some false)
 end.

Definition types Γ Δ A B : action bool :=
 compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
   Δ (T.tSort Sort.type0) (Sort.super Sort.type0) A B.

Fixpoint compare_list {X : Type} (check : X -> X -> action bool) (xs ys : list X) : action bool :=
 match xs,ys with
 | [],[] => pure (Some true)
 | x::xs,y::ys => and_then (check x y) (fun _ => compare_list check xs ys)
 | _,_ => pure (Some false)
 end.

(** Each substitution contains only that operand's preceding arguments.
    A local definition contributes its own instantiated body on both sides. *)
Fixpoint telescope Γ Δ values values' (tel tel' : E.context) xs ys : action bool :=
 match tel,tel' with
 | [],[] => match xs,ys with [],[] => pure (Some true) | _,_ => pure (Some false) end
 | d::tel,e::tel' =>
   if eqb d.(B.decl_name).(binder_relevance) e.(B.decl_name).(binder_relevance) then
     match d.(B.decl_body),e.(B.decl_body) with
     | Some body,Some body' =>
       telescope Γ Δ (TemplateSyntaxSharing.shared_subst0 values body :: values) (TemplateSyntaxSharing.shared_subst0 values' body' :: values')
         tel tel' xs ys
     | None,None =>
       match xs,ys with
       | x::xs,y::ys =>
         and_then (compare Γ (TemplateSyntaxSharing.shared_subst0 values d.(B.decl_type))
           (template_relevance_sort d.(B.decl_name).(binder_relevance))
           Δ (TemplateSyntaxSharing.shared_subst0 values' e.(B.decl_type))
           (template_relevance_sort e.(B.decl_name).(binder_relevance)) x y)
           (fun _ => telescope Γ Δ (x::values) (y::values') tel tel' xs ys)
       | _,_ => pure (Some false)
       end
     | _,_ => pure None
     end
   else pure (Some false)
 | _,_ => pure (Some false)
 end.

Definition typed Γ Δ t u : action bool :=
 if template_partial_shortcut t u then pure (Some true) else
 let* A := infer Γ t in let* s := sort_of Γ A in
 let* B := infer Δ u in let* r := sort_of Δ B in
 and_then (types Γ Δ A B) (fun _ => compare Γ A s Δ B r t u).

(** Type comparisons finish before entering the two recursive contexts.
    Bodies retain their own declared type, relevance and block lifting. *)
Definition recursive_block Γ Δ (ds es : B.mfixpoint T.term) : action bool :=
 and_then
   (compare_list (fun d e =>
     if Nat.eqb d.(B.rarg) e.(B.rarg) &&
       eqb d.(B.dname).(binder_relevance) e.(B.dname).(binder_relevance)
     then types Γ Δ d.(B.dtype) e.(B.dtype) else pure (Some false)) ds es)
   (fun _ => compare_list (fun d e =>
     compare (template_fix_context ds ++ Γ) (TemplateSyntaxSharing.shared_lift (List.length ds) 0 d.(B.dtype))
       (template_relevance_sort d.(B.dname).(binder_relevance))
       (template_fix_context es ++ Δ) (TemplateSyntaxSharing.shared_lift (List.length es) 0 e.(B.dtype))
       (template_relevance_sort e.(B.dname).(binder_relevance)) d.(B.dbody) e.(B.dbody)) ds es).

Definition context_relevances (xs ys : list aname) :=
 lazy_forallb2 (fun x y => eqb x.(binder_relevance) y.(binder_relevance)) xs ys.

Definition case_step declarations universes Γ Δ ci
 (p p' : T.predicate T.term) c c' (brs brs' : list (T.branch T.term)) : action bool :=
 let* (md,id) := pure (template_inductive declarations ci.(ci_ind)) in
 and_then (pure (universes.(template_instance_compare) p.(T.puinst) p'.(T.puinst))) (fun _ =>
 let components :=
   match p.(T.pinvert),p'.(T.pinvert) with
   | Some indices,Some indices' =>
     and_then (telescope Γ Δ [] []
       (template_inductive_telescope p.(T.puinst) md id)
       (template_inductive_telescope p'.(T.puinst) md id)
       (p.(T.pparams) ++ indices) (p'.(T.pparams) ++ indices')) (fun _ =>
       compare Γ (T.mkApps (T.tInd ci.(ci_ind) p.(T.puinst)) (p.(T.pparams) ++ indices))
         (subst_instance p.(T.puinst) id.(E.ind_sort))
         Δ (T.mkApps (T.tInd ci.(ci_ind) p'.(T.puinst)) (p'.(T.pparams) ++ indices'))
         (subst_instance p'.(T.puinst) id.(E.ind_sort)) c c')
   | _,_ => and_then (compare_list (typed Γ Δ) p.(T.pparams) p'.(T.pparams))
       (fun _ => typed Γ Δ c c')
   end in
 and_then components (fun _ =>
 if context_relevances p.(T.pcontext) p'.(T.pcontext) then
   let* predctx := pure (template_predicate_context ci md id p) in
   let* predctx' := pure (template_predicate_context ci md id p') in
   and_then (types (predctx ++ Γ) (predctx' ++ Δ) p.(T.preturn) p'.(T.preturn)) (fun _ =>
     let fix branches k xs ys :=
       match xs,ys with
       | [],[] => pure (Some true)
       | x::xs,y::ys =>
         if context_relevances x.(T.bcontext) y.(T.bcontext) then
           let* cd := pure (nth_error id.(E.ind_ctors) k) in
           let* (fields,result) := pure (template_branch_application ci md id p cd k x.(T.bcontext)) in
           let* (fields',result') := pure (template_branch_application ci md id p' cd k y.(T.bcontext)) in
           and_then (compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
             (fields' ++ Δ) result' (template_relevance_sort ci.(ci_relevance))
             x.(T.bbody) y.(T.bbody)) (fun _ => branches (S k) xs ys)
         else pure (Some false)
       | _,_ => pure (Some false)
       end in branches 0 brs brs')
 else pure (Some false))).

Definition neutral_step declarations universes Γ Δ t u : action bool :=
 if template_partial_shortcut t u then pure (Some true) else
 match t,u with
 | T.tRel i,T.tRel j => pure (Some (Nat.eqb i j))
 | T.tConst kn inst,T.tConst kn' inst' =>
   pure (if eqb kn kn' then universes.(template_instance_compare) inst inst' else Some false)
 | T.tInd ind inst,T.tInd ind' inst' =>
   pure (if eqb ind ind' then template_masked_compare universes ind inst inst' else Some false)
 | T.tConstruct ind k inst,T.tConstruct ind' k' inst' =>
   pure (if eqb ind ind' && Nat.eqb k k' then template_masked_compare universes ind inst inst' else Some false)
 | T.tProj p c,T.tProj p' c' =>
   if eqb p p' then neutral Γ Δ c c' else pure (Some false)
 | T.tApp f xs,T.tApp g ys =>
   and_then (neutral Γ Δ f g) (fun _ =>
     let* A := infer Γ f in let* B := infer Δ g in arguments Γ Δ A B xs ys)
 | T.tCase ci p c brs,T.tCase ci' p' c' brs' =>
   if eqb ci ci' then case_step declarations universes Γ Δ ci p p' c c' brs brs'
   else pure (Some false)
 | T.tFix ds k,T.tFix es l | T.tCoFix ds k,T.tCoFix es l =>
   if Nat.eqb k l then recursive_block Γ Δ ds es else pure (Some false)
 | T.tInt i,T.tInt j => pure (Some (eqb i j))
 | T.tFloat x,T.tFloat y => pure (Some (eqb x y))
 | T.tString x,T.tString y => pure (Some (eqb x y))
 | T.tArray u xs d A,T.tArray u' ys d' A' =>
   and_then (pure (universes.(template_instance_compare) [u] [u'])) (fun _ =>
   and_then (compare Γ (T.tSort (sType u)) (Sort.super (sType u)) Δ (T.tSort (sType u')) (Sort.super (sType u')) A A') (fun _ =>
   and_then (compare Γ A (sType u) Δ A' (sType u') d d') (fun _ =>
   compare_list (compare Γ A (sType u) Δ A' (sType u')) xs ys)))
 | T.tLambda _ _ _,_ | _,T.tLambda _ _ _
 | T.tCast _ _ _,_ | _,T.tCast _ _ _
 | T.tLetIn _ _ _ _,_ | _,T.tLetIn _ _ _ _
 | T.tEvar _ _,_ | _,T.tEvar _ _ | T.tVar _,_ | _,T.tVar _
 | T.tInt _,_ | _,T.tInt _ | T.tFloat _,_ | _,T.tFloat _
 | T.tString _,_ | _,T.tString _ | T.tArray _ _ _ _,_ | _,T.tArray _ _ _ _ => pure (Some false)
 | _,_ => pure (Some false)
 end.

Definition record_step declarations universes Γ Δ ind inst args inst' args' t u : action bool :=
 let* (md,id) := pure (template_inductive declarations ind) in
 let* cd := pure (nth_error id.(E.ind_ctors) 0) in
 and_then (pure (universes.(template_instance_compare) inst inst')) (fun _ =>
 telescope Γ Δ [] []
   (template_constructor_telescope ind inst md cd)
   (template_constructor_telescope ind inst' md cd)
   (args ++ template_record_projections ind md.(E.ind_npars) id.(E.ind_projs) t)
   (args' ++ template_record_projections ind md.(E.ind_npars) id.(E.ind_projs) u)).

Definition compare_step declarations universes Γ A s Δ B r t u : action bool :=
 if template_partial_shortcut t u then pure (Some true) else
 if Sort.is_sprop s && Sort.is_sprop r then pure (Some true) else
 if template_native_disjoint t u then pure (Some false) else
 let* A' := head Γ A in let* B' := head Δ B in
 match A',B' with
 | T.tProd na dom cod,T.tProd nb dom' cod' =>
   if eqb na.(binder_relevance) nb.(binder_relevance) then
     let* f := head Γ t in let* g := head Δ u in
     compare (E.vass na dom :: Γ) cod s (E.vass nb dom' :: Δ) cod' r
       (T.mkApps (TemplateSyntaxSharing.shared_lift 1 0 f) [T.tRel 0]) (T.mkApps (TemplateSyntaxSharing.shared_lift 1 0 g) [T.tRel 0])
   else pure (Some false)
 | T.tProd _ _ _,_ | _,T.tProd _ _ _ => pure (Some false)
 | _,_ =>
   let* t' := head Γ t in let* u' := head Δ u in
   let '(h,args) := AstUtils.decompose_app A' in
   let '(h',args') := AstUtils.decompose_app B' in
   let is_record h := match h with
     | T.tInd ind _ => match template_inductive declarations ind with
       | Some (_,id) => template_eta_record id | None => false end
     | _ => false end in
   if is_record h || is_record h' then
     match h,h' with
     | T.tInd ind inst,T.tInd ind' inst' =>
       if eqb ind ind' then record_step declarations universes Γ Δ ind inst args inst' args' t' u'
       else pure (Some false)
     | _,_ => pure (Some false)
     end
   else
     match t',u' with
     | T.tSort x,T.tSort y => pure (universes.(template_sort_compare) x y)
     | T.tProd na dom cod,T.tProd nb dom' cod' =>
       if eqb na.(binder_relevance) nb.(binder_relevance) then
         and_then (types Γ Δ dom dom') (fun _ =>
           types (E.vass na dom :: Γ) (E.vass nb dom' :: Δ) cod cod')
       else pure (Some false)
     | _,_ => neutral Γ Δ t' u'
     end
 end.

Definition step declarations universes q :
 orec template_split_request template_split_response (template_split_response q) :=
 match q with
 | split_local (request_compare Γ A s t u) => compare_step declarations universes Γ A s Γ A s t u
 | split_local (request_neutral Γ t u) => neutral_step declarations universes Γ Γ t u
 | split_local q => template_split_import (TemplatePartial.step declarations universes q)
 | split_compare Γ A s Δ B r t u => compare_step declarations universes Γ A s Δ B r t u
 | split_neutral Γ Δ t u => neutral_step declarations universes Γ Δ t u
 end.
End TemplateSplit.

Definition template_split_run declarations universes q :=
 computational_pfix (TemplateSplit.step declarations universes) q.


(** The shared-context entry point starts with diagonal provenance. Every
    subsequent binder extension and inferred type remains side-specific. *)
Definition isconv_template_split declarations universes Γ A s t u : partial (option bool) :=
 template_split_run declarations universes (split_compare Γ A s Γ A s t u).

Lemma template_split_run_graph declarations universes q
 (h : defined (template_split_run declarations universes q)) :
 graph (TemplateSplit.step declarations universes) q
   (value (template_split_run declarations universes q) h).
Proof. apply computational_pfix_graph. Qed.

Lemma template_split_graph_value declarations universes q result :
 graph (TemplateSplit.step declarations universes) q result ->
 template_split_run declarations universes q ↦ result.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

(** * The join of two inferred types (ruling (c) of TO_REVIEW note 45b)

    The two terms of an inference-mode comparison have principal types that
    agree up to the final sorts of their arities.  The comparison runs at
    their join: both types are put in weak head normal form; two sorts of
    one family give their supremum; two products of one binder relevance
    convert their domains and join their codomains under the left binder;
    every other pair is converted and the left head is kept.  The answer
    [Some None] means that the two types have no join, [None] that a
    request was undefined. *)
Record template_join_request := join_types {
  join_context : E.context;
  join_left : T.term;
  join_right : T.term
}.

Definition template_join_response (_ : template_join_request) : Type :=
  option (option T.term).

(** The supremum of two sorts of one family. *)
Definition template_sort_join (b a : sort) : option sort :=
  match b, a with
  | sType u, sType v => Some (sType (Universe.sup u v))
  | sProp, sProp => Some sProp
  | sSProp, sSProp => Some sSProp
  | _, _ => None
  end.

Variant template_join_heads_view :=
| join_heads_sorts (b a : sort)
| join_heads_prods (na : aname) (D B' : T.term) (na' : aname) (D' A' : T.term)
| join_heads_other.

Definition template_join_heads HB HA :=
  match HB, HA with
  | T.tSort b, T.tSort a => join_heads_sorts b a
  | T.tProd na D B', T.tProd na' D' A' => join_heads_prods na D B' na' D' A'
  | _, _ => join_heads_other
  end.

Section Join.
Context (run : forall q, partial (template_split_response q)).

(** The conversion of two types at the shared sort-of-sorts annotation. *)
Definition template_types_conv Γ B A : partial (option bool) :=
  run (split_compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
    Γ (T.tSort Sort.type0) (Sort.super Sort.type0) B A).

Definition template_join_step (q : template_join_request) :
    orec template_join_request template_join_response (template_join_response q) :=
  let '(join_types Γ B A) := q in
  orec_bind (o_lift (run (split_local (request_whnf Γ B)))) (fun hB =>
  match hB with
  | None => o_ret None
  | Some HB =>
  orec_bind (o_lift (run (split_local (request_whnf Γ A)))) (fun hA =>
  match hA with
  | None => o_ret None
  | Some HA =>
  match template_join_heads HB HA with
  | join_heads_sorts b a =>
      o_ret (Some (option_map T.tSort (template_sort_join b a)))
  | join_heads_prods na D B' na' D' A' =>
      if eqb na.(binder_relevance) na'.(binder_relevance) then
        orec_bind (o_lift (template_types_conv Γ D D')) (fun domains =>
        match domains with
        | Some true =>
            o_rec (join_types (E.vass na D :: Γ) B' A') (fun codomains =>
            o_ret (match codomains with
              | Some (Some J) => Some (Some (T.tProd na D J))
              | other => other
              end))
        | Some false => o_ret (Some None)
        | None => o_ret None
        end)
      else o_ret (Some None)
  | join_heads_other =>
      orec_bind (o_lift (template_types_conv Γ HB HA)) (fun answer =>
      o_ret (match answer with
        | Some true => Some (Some HB)
        | Some false => Some None
        | None => None
        end))
  end
  end)
  end).

Definition template_join_with Γ B A : partial (option (option T.term)) :=
  computational_pfix template_join_step (join_types Γ B A).
End Join.

(** Shared inference-mode comparison pipeline. The runner chooses the
    completed or staged backend; the order and rejection behavior are shared.
    Both terms are inferred, their types are joined, and the terms are
    compared at the join (ruling (c) of note 45b). *)
Definition infer_template_conversion_with
 (run : forall q, partial (template_split_response q)) Γ t u : partial (option bool) :=
 p_bind (run (split_local (request_infer Γ t))) (fun inferred =>
 match inferred with
 | None => p_ret None
 | Some A => p_bind (run (split_local (request_infer Γ u))) (fun inferred' =>
   match inferred' with
   | None => p_ret None
   | Some B => p_bind (template_join_with run Γ A B) (fun joined =>
     match joined with
     | None => p_ret None
     | Some None => p_ret (Some false)
     | Some (Some J) => p_bind (run (split_local (request_sort Γ J))) (fun sorted =>
       match sorted with
       | None => p_ret None
       | Some sJ => run (split_compare Γ J sJ Γ J sJ t u)
       end)
     end)
   end)
 end).

Definition infer_template_conversion_split declarations universes Γ t u : partial (option bool) :=
 infer_template_conversion_with (template_split_run declarations universes) Γ t u.

(** The comparison rules are shared by completed and staged environments.
    Only the bare inductive reader may consult a pending signature. *)
Definition template_split_shared_request (q : template_split_request) : bool :=
 match q with
 | split_local (request_infer _ (T.tInd _ _)) => false
 | _ => true
 end.

(** The runner is computational data. Its refinement proof belongs to the
    backend interface used by correctness proofs, not to executable inputs. *)
Class template_split_driver (declarations : E.global_declarations)
    (universes : template_universe_comparison) := {
 (** Completed environments admit the recursive ordinary comparator. Pending
     signatures retain their dedicated staged reference contract. *)
 template_backend_completed : bool;
 (** A specialized frontend may explicitly select split execution. Certified
     shortcuts instead retain the recursive ordinary comparison policy. *)
 template_backend_prefer_split : bool;
 (** Optional one-context entry proposal. None is a decline, not a request to
     execute the typed split reference. Correctness is supplied by the source
     contract, independently of the split executor's refinement laws. *)
 (** Selected local requests may use the refined executor directly. *)
 template_backend_execute_selected : template_split_request -> bool;
 template_backend_conversion_probe : E.context -> T.term -> T.term -> partial (option bool);
 template_split_body : forall q, orec template_split_request template_split_response (template_split_response q);
 template_split_execute : forall q, partial (template_split_response q)
}.
Arguments template_backend_completed {declarations universes} {_}.
Arguments template_backend_prefer_split {declarations universes} {_}.
Arguments template_backend_execute_selected {declarations universes} {_} _.
Arguments template_backend_conversion_probe {declarations universes} {_} _ _ _.

Class template_split_backend (declarations : E.global_declarations)
    (universes : template_universe_comparison) := {
 template_backend_driver :> template_split_driver declarations universes;
 template_split_body_step : forall q, template_split_shared_request q = true ->
   template_split_body q = TemplateSplit.step declarations universes q;
 template_split_execute_graph : forall q (witness : defined (template_split_execute q)),
   graph template_split_body q (value (template_split_execute q) witness);
 template_split_graph_execute : forall q result,
   graph template_split_body q result -> template_split_execute q ↦ result
}.
#[global] Existing Instance template_backend_driver.

Arguments template_split_body {declarations universes} {_} q.
Arguments template_split_body_step {declarations universes} {_} q _.

Ltac template_split_unfold backend :=
 lazymatch goal with
 | |- ?run (?step ?q) ?result =>
     change (orec_returns (@template_split_body _ _ backend)
       (@template_split_body _ _ backend q) result);
     rw (@template_split_body_step _ _ backend q eq_refl)
 end.

Definition template_reference_backend declarations universes (completed : bool)
 (body : forall q, orec template_split_request template_split_response (template_split_response q))
 (shared : forall q, template_split_shared_request q = true ->
   body q = TemplateSplit.step declarations universes q) : template_split_backend declarations universes.
Proof.
 refine {| template_backend_driver :=
   {| template_backend_completed := completed; template_backend_prefer_split := false;
      template_backend_execute_selected := fun _ => false;
      template_backend_conversion_probe := fun _ _ _ => p_ret None;
      template_split_body := body; template_split_execute := computational_pfix body |};
   template_split_body_step := shared |}.
 - apply computational_pfix_graph.
 - intros q result execution. now apply computational_pfix_graph_iff.
Defined.

#[global] Instance template_completed_backend declarations universes :
    template_split_backend declarations universes | 100 :=
 template_reference_backend declarations universes true (TemplateSplit.step declarations universes)
   (fun _ _ => eq_refl).

Section Execution.
Context (declarations : E.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_backend_call q result : graph body q result -> exec (o_rec q o_ret) result.
Proof. intro called. econstructor; [exact called|constructor]. Qed.

Lemma template_backend_head Γ t result :
 graph body (split_local (request_whnf Γ t)) result -> exec (TemplateSplit.head Γ t) result.
Proof. exact (template_backend_call (split_local (request_whnf Γ t)) result). Qed.
Lemma template_backend_infer Γ t result :
 graph body (split_local (request_infer Γ t)) result -> exec (TemplateSplit.infer Γ t) result.
Proof. exact (template_backend_call (split_local (request_infer Γ t)) result). Qed.
Lemma template_backend_compare Γ A s Δ B r t u result :
 graph body (split_compare Γ A s Δ B r t u) result -> exec (TemplateSplit.compare Γ A s Δ B r t u) result.
Proof. exact (template_backend_call (split_compare Γ A s Δ B r t u) result). Qed.
Lemma template_backend_neutral Γ Δ t u result :
 graph body (split_neutral Γ Δ t u) result -> exec (TemplateSplit.neutral Γ Δ t u) result.
Proof. exact (template_backend_call (split_neutral Γ Δ t u) result). Qed.

Lemma template_backend_bind {X Y} (first : TemplateSplit.action X)
 (next : X -> TemplateSplit.action Y) x result :
 exec first (Some x) -> exec (next x) result -> exec (TemplateSplit.bind first next) result.
Proof. intros called continued. unfold TemplateSplit.bind. eapply orec_returns_bind; eassumption. Qed.

Lemma template_backend_arguments_cons Γ Δ A B na dom cod nb dom' cod' x xs y ys answer result
 (left : graph body (split_local (request_whnf Γ A)) (Some (T.tProd na dom cod)))
 (right : graph body (split_local (request_whnf Δ B)) (Some (T.tProd nb dom' cod')))
 (names : eqb na.(binder_relevance) nb.(binder_relevance) = true)
 (argument : graph body (split_compare Γ dom (template_relevance_sort na.(binder_relevance))
   Δ dom' (template_relevance_sort nb.(binder_relevance)) x y) (Some answer))
 (rest : exec (if answer then TemplateSplit.arguments Γ Δ
   (T.subst0 [x] cod) (T.subst0 [y] cod') xs ys else o_ret (Some false)) result) :
 exec (TemplateSplit.arguments Γ Δ A B (x :: xs) (y :: ys)) result.
Proof.
 cbn [TemplateSplit.arguments].
 eapply template_backend_bind; [apply template_backend_head; exact left|].
 eapply template_backend_bind; [apply template_backend_head; exact right|]. cbn [binder_relevance]. rw names.
 unfold TemplateSplit.and_then.
 eapply template_backend_bind; [apply template_backend_compare; exact argument|exact rest].
Qed.

Lemma template_backend_application Γ Δ f xs g ys A B result
 (shortcut : template_partial_shortcut (T.tApp f xs) (T.tApp g ys) = false)
 (heads : graph body (split_neutral Γ Δ f g) (Some true))
 (left : graph body (split_local (request_infer Γ f)) (Some A))
 (right : graph body (split_local (request_infer Δ g)) (Some B))
 (arguments : exec (TemplateSplit.arguments Γ Δ A B xs ys) result) :
 graph body (split_neutral Γ Δ (T.tApp f xs) (T.tApp g ys)) result.
Proof.
 apply (orec_returns_graph body (split_neutral Γ Δ (T.tApp f xs) (T.tApp g ys))).
 template_split_unfold backend.
 change (exec (TemplateSplit.neutral_step declarations universes Γ Δ (T.tApp f xs) (T.tApp g ys)) result).
 unfold TemplateSplit.neutral_step. rw shortcut.
 unfold TemplateSplit.and_then.
 eapply template_backend_bind; [apply template_backend_neutral; exact heads|].
 eapply template_backend_bind; [apply template_backend_infer; exact left|].
 eapply template_backend_bind; [apply template_backend_infer; exact right|exact arguments].
Qed.

Lemma template_backend_projection Γ Δ p q c d result
 (shortcut : template_partial_shortcut (T.tProj p c) (T.tProj q d) = false)
 (same : eqb p q = true)
 (scrutinees : graph body (split_neutral Γ Δ c d) result) :
 graph body (split_neutral Γ Δ (T.tProj p c) (T.tProj q d)) result.
Proof.
 apply (orec_returns_graph body (split_neutral Γ Δ (T.tProj p c) (T.tProj q d))).
 template_split_unfold backend.
 change (exec (TemplateSplit.neutral_step declarations universes Γ Δ (T.tProj p c) (T.tProj q d)) result).
 unfold TemplateSplit.neutral_step. rw shortcut same. apply template_backend_neutral. exact scrutinees.
Qed.
End Execution.

(** Completed-environment specialization used by split conversion proofs. *)
Definition template_split_bind declarations universes :=
  @template_backend_bind declarations universes (template_completed_backend declarations universes).
Arguments template_split_bind _ _ {X Y}.
