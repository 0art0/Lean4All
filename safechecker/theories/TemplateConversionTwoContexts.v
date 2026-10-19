(* Distributed under the terms of the MIT license. *)
(** Two-context experiment for neutral projections and application spines.
    Each side exposes its own type and extends its own context under eta.
    Record eta, cases, and recursive-block comparison are not implemented here;
    this experiment does not replace the public conversion checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateSyntaxEquality PartialFixpoint PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module T := Ast.
Module E := Ast.Env.
Module B := TemplateBasicAst.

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
         (fun _ => arguments Γ Δ (T.subst0 [x] cod) (T.subst0 [y] cod') xs ys)
     else o_ret (Some false)
   | _,_ => o_ret None
   end
 | _,_ => o_ret (Some false)
 end.

Definition neutral_step universes Γ Δ t u : action bool :=
 if template_partial_shortcut t u then o_ret (Some true) else
 match t,u with
 | T.tRel i,T.tRel j => o_ret (Some (Nat.eqb i j))
 | T.tConst kn inst,T.tConst kn' inst' =>
   pure (if eqb kn kn' then universes.(template_instance_compare) inst inst' else Some false)
 | T.tInd ind inst,T.tInd ind' inst' =>
   pure (if eqb ind ind' then universes.(template_instance_compare) inst inst' else Some false)
 | T.tConstruct ind k inst,T.tConstruct ind' k' inst' =>
   pure (if eqb ind ind' && Nat.eqb k k' then universes.(template_instance_compare) inst inst' else Some false)
 | T.tProj p c,T.tProj p' c' =>
   if eqb p p' then neutral Γ Δ c c' else o_ret (Some false)
 | T.tApp f xs,T.tApp g ys =>
   and_then (neutral Γ Δ f g) (fun _ =>
     let* A := infer Γ f in let* B := infer Δ g in arguments Γ Δ A B xs ys)
 | T.tCase _ _ _ _,_ | _,T.tCase _ _ _ _
 | T.tFix _ _,_ | _,T.tFix _ _ | T.tCoFix _ _,_ | _,T.tCoFix _ _ => o_ret None
 | _,_ => o_ret (Some false)
 end.

Definition compare_step declarations universes Γ A s Δ B r t u : action bool :=
 if template_partial_shortcut t u then o_ret (Some true) else
 if Sort.is_sprop s && Sort.is_sprop r then o_ret (Some true) else
 let* A' := head Γ A in let* B' := head Δ B in
 match A',B' with
 | T.tProd na dom cod,T.tProd nb dom' cod' =>
   if eqb na.(binder_relevance) nb.(binder_relevance) then
     compare (E.vass na dom :: Γ) cod s (E.vass nb dom' :: Δ) cod' r
       (T.mkApps (T.lift 1 0 t) [T.tRel 0]) (T.mkApps (T.lift 1 0 u) [T.tRel 0])
   else o_ret (Some false)
 | _,_ =>
   let* t' := head Γ t in let* u' := head Δ u in
   let unsupported_record A :=
     let '(h,_) := AstUtils.decompose_app A in
     match h with
     | T.tInd ind _ => match template_inductive declarations ind with
       | Some (_,id) => template_eta_record id | None => false end
     | _ => false end in
   if unsupported_record A' || unsupported_record B' then o_ret None else
   match t',u' with
   | T.tSort x,T.tSort y => pure (universes.(template_sort_compare) x y)
   | T.tProd na dom cod,T.tProd nb dom' cod' =>
     if eqb na.(binder_relevance) nb.(binder_relevance) then
       and_then (compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
         Δ (T.tSort Sort.type0) (Sort.super Sort.type0) dom dom') (fun _ =>
         compare (E.vass na dom :: Γ) (T.tSort Sort.type0) (Sort.super Sort.type0)
           (E.vass nb dom' :: Δ) (T.tSort Sort.type0) (Sort.super Sort.type0) cod cod')
     else o_ret (Some false)
   | _,_ => neutral Γ Δ t' u'
   end
 end.

Definition step declarations universes q :
 orec template_split_request template_split_response (template_split_response q) :=
 match q with
 | split_local q => template_split_import (TemplatePartial.step declarations universes q)
 | split_compare Γ A s Δ B r t u => compare_step declarations universes Γ A s Δ B r t u
 | split_neutral Γ Δ t u => neutral_step universes Γ Δ t u
 end.
End TemplateSplit.

Definition template_split_run declarations universes q :=
 computational_pfix (TemplateSplit.step declarations universes) q.

Section Execution.
Context (declarations : E.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_call q result : graph body q result -> exec (o_rec q o_ret) result.
Proof. intro called. econstructor; [exact called|constructor]. Qed.

Lemma template_split_head Γ t result :
 graph body (split_local (request_whnf Γ t)) result -> exec (TemplateSplit.head Γ t) result.
Proof. exact (template_split_call (split_local (request_whnf Γ t)) result). Qed.
Lemma template_split_infer Γ t result :
 graph body (split_local (request_infer Γ t)) result -> exec (TemplateSplit.infer Γ t) result.
Proof. exact (template_split_call (split_local (request_infer Γ t)) result). Qed.
Lemma template_split_compare Γ A s Δ B r t u result :
 graph body (split_compare Γ A s Δ B r t u) result -> exec (TemplateSplit.compare Γ A s Δ B r t u) result.
Proof. exact (template_split_call (split_compare Γ A s Δ B r t u) result). Qed.
Lemma template_split_neutral Γ Δ t u result :
 graph body (split_neutral Γ Δ t u) result -> exec (TemplateSplit.neutral Γ Δ t u) result.
Proof. exact (template_split_call (split_neutral Γ Δ t u) result). Qed.

Lemma template_split_bind {X Y} (first : TemplateSplit.action X)
 (next : X -> TemplateSplit.action Y) x result :
 exec first (Some x) -> exec (next x) result -> exec (TemplateSplit.bind first next) result.
Proof. intros called continued. unfold TemplateSplit.bind. eapply orec_returns_bind; eassumption. Qed.

Lemma template_split_arguments_cons Γ Δ A B na dom cod nb dom' cod' x xs y ys answer result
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
 eapply template_split_bind; [apply template_split_head; exact left|].
 eapply template_split_bind; [apply template_split_head; exact right|]. cbn [binder_relevance]. rw names.
 unfold TemplateSplit.and_then.
 eapply template_split_bind; [apply template_split_compare; exact argument|exact rest].
Qed.

Lemma template_split_application Γ Δ f xs g ys A B result
 (shortcut : template_partial_shortcut (T.tApp f xs) (T.tApp g ys) = false)
 (heads : graph body (split_neutral Γ Δ f g) (Some true))
 (left : graph body (split_local (request_infer Γ f)) (Some A))
 (right : graph body (split_local (request_infer Δ g)) (Some B))
 (arguments : exec (TemplateSplit.arguments Γ Δ A B xs ys) result) :
 graph body (split_neutral Γ Δ (T.tApp f xs) (T.tApp g ys)) result.
Proof.
 apply (orec_returns_graph body (split_neutral Γ Δ (T.tApp f xs) (T.tApp g ys))).
 change (exec (TemplateSplit.neutral_step universes Γ Δ (T.tApp f xs) (T.tApp g ys)) result).
 unfold TemplateSplit.neutral_step. rw shortcut.
 unfold TemplateSplit.and_then.
 eapply template_split_bind; [apply template_split_neutral; exact heads|].
 eapply template_split_bind; [apply template_split_infer; exact left|].
 eapply template_split_bind; [apply template_split_infer; exact right|exact arguments].
Qed.

Lemma template_split_projection Γ Δ p q c d result
 (shortcut : template_partial_shortcut (T.tProj p c) (T.tProj q d) = false)
 (same : eqb p q = true)
 (scrutinees : graph body (split_neutral Γ Δ c d) result) :
 graph body (split_neutral Γ Δ (T.tProj p c) (T.tProj q d)) result.
Proof.
 apply (orec_returns_graph body (split_neutral Γ Δ (T.tProj p c) (T.tProj q d))).
 change (exec (TemplateSplit.neutral_step universes Γ Δ (T.tProj p c) (T.tProj q d)) result).
 unfold TemplateSplit.neutral_step. rw shortcut same. apply template_split_neutral. exact scrutinees.
Qed.
End Execution.
