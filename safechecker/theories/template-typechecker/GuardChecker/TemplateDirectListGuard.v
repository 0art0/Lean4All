(* Distributed under the terms of the MIT license. *)
(** Direct descent through constructor cases and list eliminators. Outer references must be in scope. Local recursive
    bindings are checked twice, once against their own major
    and once against the original block. Only the major inherits a mark. *)
From Stdlib Require Import List Bool Arith.PeanoNat.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import
  TemplateStructuralGuard TemplateNestedStructuralGuard.
Import ListNotations.
Module DirectList.

Fixpoint access ds (t : term) :=
  match t with
  | tRel _ => true
  | tProj _ x => access ds x
  | tApp (tProj p x) [tRel _] => thunk_field ds p && access ds x
  | _ => false
  end.

Definition accessible ds k x := closedn k x && access ds x.

Definition call_ok outer ds (arities : list nat) ctx n args :=
  let k := length ctx in
  if Nat.ltb n k then true else
  match nth_error arities (n - k) with
  | None => Nat.ltb (n - k - length arities) outer
  | Some i =>
    match nth_error args i with
    | None => false
    | Some x => accessible ds k x && descends 0 (observe ds ctx x)
    end
  end.

Definition callback t :=
  match t with
  | tLambda _ _ (tLambda _ _ (tLambda _ _ _)) => true
  | _ => false
  end.

Fixpoint on_major ds i (t : term) :=
  match i, t with
  | S j, tLambda _ _ b => on_major ds j b
  | 0, tLambda _ _ (tCase _ _ (tRel 0) _) => true
  | 0, tLambda _ _ (tApp (tConst _ _ as f) [_; _; _; step; tRel 0]) =>
    callback step && descends 0 (list_fold_head ds [Subterm [0] []] f (tRel 0))
  | _, _ => false
  end.

(** [ctx] counts exactly the local binders, with the recursive block
    immediately outside them. Closed subterms cannot name a member.
    Applied lambdas consume all arguments before the next case or
    call. A fold binds head, tail and IH in that order. *)
Fixpoint scan outer ds arities (heads : bool) ctx pending (t : term) : bool :=
  let k := length ctx in
  match pending, t with
  | mark :: rest, tLambda _ ty b =>
    closedn k ty && scan outer ds arities heads (mark :: ctx) rest b
  | _ :: _, tFix [d] 0 =>
    let i := d.(B.rarg) in
    guarded_definition ds d && closedn 0 d.(B.dtype) &&
    on_major ds i d.(B.dbody) && Nat.eqb (length pending) (S i) &&
    scan (k + length arities + outer) ds [i] heads []
      (major_arguments 0 d Unknown) d.(B.dbody) &&
    scan outer ds arities heads (Unknown :: ctx)
      (repeat Unknown i ++ [nth i pending Unknown]) d.(B.dbody)
  | _ :: _, _ => false
  | [], tLambda _ ty b =>
    closedn k ty && scan outer ds arities heads (Unknown :: ctx) [] b
  | [], tApp (tRel n) args =>
    call_ok outer ds arities ctx n args && forallb (scan outer ds arities heads ctx []) args
  | [], tApp (tLambda _ _ _ as f) args
  | [], tApp (tFix _ _ as f) args =>
    forallb (accessible ds k) args &&
    scan outer ds arities heads ctx (map (observe ds ctx) args) f
  | [], tApp (tConst _ _ as f) [a; q; b; s; xs] =>
    closedn k s && forallb (closedn k) [a;q;b;xs] ||
    (heads && forallb (closedn k) [a;q;b] && accessible ds k xs &&
     callback s &&
     let mark := list_fold_head ds ctx f xs in
     descends 0 mark &&
     scan outer ds arities heads ctx [mark; Unknown; Unknown] s)
  | [], tCase ci p c bs =>
    accessible ds k c && test_predicate_k (fun _ => true) closedn k p &&
    let fix branches i bs :=
      match bs with
      | [] => true
      | b :: rest =>
        let fields := branch_slots ds ci.(ci_ind) i b (observe ds ctx c) in
        scan outer ds arities heads (fields ++ ctx) [] b.(bbody) && branches (S i) rest
      end in branches 0 bs
  | [], _ => closedn k t
  end.

Definition check_body outer ds arities heads (d : B.def term) :=
  scan outer ds arities heads [] (major_arguments 0 d Unknown) d.(B.dbody).

(** Every member must match or fold over its major argument. A case under a
    wrapper (for example Option or Except) can expose a smaller field
    without passing through a list callback. *)
Definition guard outer ds (defs : B.mfixpoint term) :=
  let arities := rev (map (fun d => d.(B.rarg)) defs) in
  negb (Nat.eqb (length defs) 0) &&
  forallb (fun d => guarded_definition ds d && closedn 0 d.(B.dtype) &&
    on_major ds d.(B.rarg) d.(B.dbody) && check_body outer ds arities true d) defs.

(** Classification only. Both routes require the same certificate. *)
Definition cases_only outer ds (defs : B.mfixpoint term) :=
  let arities := rev (map (fun d => d.(B.rarg)) defs) in
  forallb (check_body outer ds arities false) defs.

End DirectList.

Inductive guard_route := Structural | CasePath | Eliminator | Rejected.

Definition list_guard_route outer ds is_cofix defs :=
  if negb is_cofix && template_fix_relevance_uniform defs then
    if template_structural_fix_guard ds defs then Structural
    else if DirectList.guard outer ds defs then
      if DirectList.cases_only outer ds defs then CasePath else Eliminator
    else Rejected
  else Rejected.

Definition list_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix gamma defs =>
      match list_guard_route (length gamma) ds is_cofix defs with
      | Rejected => false
      | _ => true
      end |}.
