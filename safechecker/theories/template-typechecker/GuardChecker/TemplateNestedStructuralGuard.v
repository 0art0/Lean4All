(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool Arith.PeanoNat.
From MetaRocq.Common Require Import BasicAst Kernames.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateStaged TemplateGuardSpecification.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateStructuralGuard.
Import ListNotations.
Module E := Ast.Env.
Module B := TemplateBasicAst.

(** A local helper may inherit an enclosing fixpoint's subterm information
    from the actual major argument only when it is a singleton fixpoint.
    The helper's own recursive calls must descend from that major argument. *)
Inductive guard_slot :=
| Unknown
| Subterm (origins strict : list nat)
| FunctionalField (arity : nat) (strict : list nat)
| Recursive (origin argument : nat).

Definition value slot :=
  match slot with Recursive _ _ => Unknown | _ => slot end.

Definition major_slot origin slot :=
  match slot with
  | Subterm roots strict => Subterm (origin :: roots) strict
  | _ => Subterm [origin] []
  end.

Definition strict_slot slot :=
  match slot with
  | Subterm roots strict => Subterm [] (roots ++ strict)
  | _ => Unknown
  end.

Definition descends origin slot :=
  match slot with
  | Subterm _ strict => existsb (Nat.eqb origin) strict
  | _ => false
  end.

Definition known_inductive ds ind :=
  match staged_completed_lookup ds ind.(inductive_mind) with
  | Some (E.InductiveDecl m) =>
    match m.(E.ind_finite) with
    | CoFinite => None
    | _ => option_map (fun body => (m, body)) (nth_error m.(E.ind_bodies) ind.(inductive_ind))
    end
  | _ => None
  end.

Fixpoint field_arity (t : Ast.term) :=
  match t with
  | Ast.tProd _ _ body => S (field_arity body)
  | _ => 0
  end.

Definition field_slot source field :=
  match strict_slot source, field_arity field with
  | Subterm _ strict, S arity => FunctionalField (S arity) strict
  | slot, _ => slot
  end.

Definition known_field ds p : option Ast.term :=
  match known_inductive ds p.(proj_ind) with
  | Some (m, body) =>
    if Nat.eqb m.(E.ind_npars) p.(proj_npars) then
      match nth_error body.(E.ind_projs) p.(proj_arg), body.(E.ind_ctors) with
      | Some _, [ctor] =>
        let fields := filter (fun field =>
          match field.(B.decl_body) with None => true | Some _ => false end)
          (rev ctor.(E.cstr_args)) in
        option_map B.decl_type (nth_error fields p.(proj_arg))
      | _, _ => None
      end
    else None
  | None => None
  end.

(** Positive arity alone is insufficient. A polymorphic field may be
    instantiated at the enclosing inductive and return the input unchanged.
    Restrict forcing to the sole field of a unary record, of type U -> A
    where U is a closed unit type and A is the record parameter. *)
Definition unit_domain ds ind :=
  match known_inductive ds ind with
  | Some (m, b) =>
    match m.(E.ind_npars), b.(E.ind_indices), b.(E.ind_ctors) with
    | 0, [], [c] =>
      match c.(E.cstr_args) with [] => true | _ => false end
    | _, _, _ => false
    end
  | None => false
  end.

(** Lean's [Unit] is a transparent alias of [PUnit]. Only expose a
    single completed declaration whose body is itself an inductive. *)
Definition unit_type ds ty :=
  match ty with
  | Ast.tInd ind _ => unit_domain ds ind
  | Ast.tConst k _ =>
    match staged_completed_lookup ds k with
    | Some (E.ConstantDecl c) =>
      match c.(E.cst_opaque), c.(E.cst_quot), c.(E.cst_body) with
      | false, None, Some (Ast.tInd ind _) => unit_domain ds ind
      | _, _, _ => false
      end
    | _ => false
    end
  | _ => false
  end.

Definition thunk_field ds p :=
  match p.(proj_npars), p.(proj_arg), known_inductive ds p.(proj_ind) with
  | 1, 0, Some (m, b) =>
    match m.(E.ind_npars), b.(E.ind_indices), b.(E.ind_projs), b.(E.ind_ctors) with
    | 1, [], [_], [c] =>
      match c.(E.cstr_args) with
      | [a] =>
        match a.(B.decl_body), a.(B.decl_type) with
        | None, Ast.tProd _ domain (Ast.tRel 1) => unit_type ds domain
        | _, _ => false
        end
      | _ => false
      end
    | _, _, _, _ => false
    end
  | _, _, _ => false
  end.

Definition projected_thunk ds (f : Ast.term) :=
  match f with Ast.tProj p _ => thunk_field ds p | _ => false end.

Definition applied_slot slot n :=
  match slot with
  | FunctionalField arity strict =>
    if Nat.eqb n arity then Subterm [] strict else Unknown
  | _ => Unknown
  end.

Fixpoint observe ds ctx (t : Ast.term) : guard_slot :=
  match t with
  | Ast.tRel n => nth n ctx Unknown
  | Ast.tCast t _ _ => observe ds ctx t
  | Ast.tLetIn _ v _ b => observe ds (value (observe ds ctx v) :: ctx) b
  | Ast.tProj p t =>
    match known_field ds p with
    | Some field => field_slot (observe ds ctx t) field
    | None => Unknown
    end
  | Ast.tApp f args =>
    if projected_thunk ds f
    then applied_slot (observe ds ctx f) (length args)
    else Unknown
  | _ => Unknown
  end.

Fixpoint recursive_domain ds index (t : Ast.term) :=
  match t with
  | Ast.tProd _ domain body =>
    match index with
    | O =>
      match template_guard_skeleton domain with
      | PCUICAst.tInd ind _ _ =>
        match known_inductive ds ind with Some _ => true | None => false end
      | _ => false
      end
    | S index => recursive_domain ds index body
    end
  | _ => false
  end.

Fixpoint consumes_major index (t : Ast.term) :=
  match t with
  | Ast.tLambda _ _ body =>
    match index with O => true | S index => consumes_major index body end
  | _ => false
  end.

Definition guarded_definition ds (d : B.def Ast.term) :=
  recursive_domain ds d.(B.rarg) d.(B.dtype) &&
  consumes_major d.(B.rarg) d.(B.dbody).

Definition branch_slots ds ind ctor (b : Ast.branch Ast.term) slot :=
  let n := length b.(Ast.bcontext) in
  let fields := match known_inductive ds ind with
                | Some (_, body) => nth_error body.(E.ind_ctors) ctor
                | None => None
                end in
  match fields with
  | Some c =>
    let args := c.(E.cstr_args) in
    if Nat.eqb (length args) n then
      map (fun d => match d.(B.decl_body) with
                    | None => field_slot slot d.(B.decl_type)
                    | Some _ => Unknown
                    end) args
    else repeat Unknown n
  | None => repeat Unknown n
  end.

Definition recursive_context origin (defs : B.mfixpoint Ast.term) :=
  rev (map (fun d => Recursive origin d.(B.rarg)) defs).

Definition major_arguments origin (d : B.def Ast.term) incoming :=
  repeat Unknown d.(B.rarg) ++ [major_slot origin incoming].

(** In a list fold the head is a child of the scrutinee, but the
    induction hypothesis is a computed result. Only the head acquires
    descent information. Check the actual code of the already checked
    constant, not its name. Under [A Q nil cons xs] the cons branch has
    [tail; head; xs; cons; nil; Q; A; fix] in relative order. *)
Definition list_fold_case (body : Ast.term) : option (inductive * Ast.branch Ast.term) :=
  match body with
  | Ast.tFix [d] 0 =>
    match d.(B.rarg), d.(B.dbody) with
    | 4, Ast.tLambda _ _ (Ast.tLambda _ _ (Ast.tLambda _ _
           (Ast.tLambda _ _ (Ast.tLambda _ _
             (Ast.tCase ci _ (Ast.tRel 0) [nilb; consb]))))) =>
      match ci.(ci_npar), nilb.(Ast.bcontext), consb.(Ast.bcontext),
            nilb.(Ast.bbody), consb.(Ast.bbody) with
      | 1, [], [_; _], Ast.tRel 2,
        Ast.tApp (Ast.tRel 3) [Ast.tRel 1; Ast.tRel 0;
          Ast.tApp (Ast.tRel 7) [Ast.tRel 6; Ast.tRel 5; Ast.tRel 4;
                                  Ast.tRel 3; Ast.tRel 0]] =>
        Some (ci.(ci_ind), consb)
      | _, _, _, _, _ => None
      end
    | _, _ => None
    end
  | _ => None
  end.

(** Both fields must be ordinary arguments. Do not transfer a mark
    through a local definition or an applied functional field here. *)
Definition list_fields slots :=
  match slots with
  | [tail; head] =>
    match tail, head with
    | Subterm _ _, Subterm roots strict => Subterm roots strict
    | _, _ => Unknown
    end
  | _ => Unknown
  end.

Definition list_fold_head ds ctx (f xs : Ast.term) : guard_slot :=
  match f with
  | Ast.tConst k _ =>
    match staged_completed_lookup ds k with
    | Some (E.ConstantDecl c) =>
      match c.(E.cst_opaque), c.(E.cst_quot), c.(E.cst_body) with
      | false, None, Some body =>
        match list_fold_case body with
        | Some (ind, consb) =>
          list_fields (branch_slots ds ind 1 consb (observe ds ctx xs))
        | None => Unknown
        end
      | _, _, _ => Unknown
      end
    | _ => Unknown
    end
  | _ => Unknown
  end.

Section CheckNested.
Variable list_steps : bool.

Fixpoint check_nested_using ds depth ctx pending (t : Ast.term) : bool :=
  match t with
  | Ast.tRel n =>
    match nth n ctx Unknown with
    | Recursive origin arg => descends origin (nth arg pending Unknown)
    | _ => true
    end
  | Ast.tApp f args =>
    (match list_steps, args with
     | true, [a; motive; base; step; xs] =>
       check_nested_using ds depth ctx [] a &&
       check_nested_using ds depth ctx [] motive &&
       check_nested_using ds depth ctx [] base &&
       check_nested_using ds depth ctx [] xs &&
       let supplied := match step with
         | Ast.tLambda _ _ (Ast.tLambda _ _ (Ast.tLambda _ _ _)) =>
           [list_fold_head ds ctx f xs; Unknown; Unknown]
         | _ => []
         end in
       check_nested_using ds depth ctx supplied step
     | _, _ => forallb (check_nested_using ds depth ctx []) args
     end) &&
    check_nested_using ds depth ctx (map (fun x => value (observe ds ctx x)) args ++ pending) f
  | Ast.tLambda _ a b =>
    check_nested_using ds depth ctx [] a &&
    match pending with
    | [] => check_nested_using ds depth (Unknown :: ctx) [] b
    | x :: xs => check_nested_using ds depth (x :: ctx) xs b
    end
  | Ast.tProd _ a b =>
    check_nested_using ds depth ctx [] a && check_nested_using ds depth (Unknown :: ctx) [] b
  | Ast.tLetIn _ v a b =>
    check_nested_using ds depth ctx [] a && check_nested_using ds depth ctx [] v &&
    check_nested_using ds depth (value (observe ds ctx v) :: ctx) pending b
  | Ast.tCast t _ a => check_nested_using ds depth ctx [] a && check_nested_using ds depth ctx pending t
  | Ast.tCase ci p c bs =>
    check_nested_using ds depth ctx [] c &&
    forallb (check_nested_using ds depth ctx []) p.(Ast.pparams) &&
    (match p.(Ast.pinvert) with
     | None => true
     | Some args => forallb (check_nested_using ds depth ctx []) args
     end) &&
    check_nested_using ds depth (repeat Unknown (length p.(Ast.pcontext)) ++ ctx) [] p.(Ast.preturn) &&
    let field := observe ds ctx c in
    let fix branches i bs :=
      match bs with
      | [] => true
      | b :: rest =>
        check_nested_using ds depth (branch_slots ds ci.(ci_ind) i b field ++ ctx) pending b.(Ast.bbody) &&
        branches (S i) rest
      end
    in branches 0 bs
  | Ast.tFix defs i =>
    forallb (fun d => guarded_definition ds d && check_nested_using ds depth ctx [] d.(B.dtype)) defs &&
    let incoming := match defs, i with [d], O => nth d.(B.rarg) pending Unknown | _, _ => Unknown end in
    let inner := recursive_context depth defs ++ ctx in
    forallb (fun d => check_nested_using ds (S depth) inner (major_arguments depth d incoming) d.(B.dbody)) defs
  | Ast.tCoFix _ _ => false
  | Ast.tProj _ t | Ast.tStr _ _ t => check_nested_using ds depth ctx [] t
  | Ast.tArray _ elems default type =>
    check_nested_using ds depth ctx [] type && check_nested_using ds depth ctx [] default &&
    forallb (check_nested_using ds depth ctx []) elems
  | Ast.tEvar _ args => forallb (check_nested_using ds depth ctx []) args
  | _ => true
  end.

Definition nested_structural_fix_guard_using ds (defs : B.mfixpoint Ast.term) :=
  match defs with
  | [] => false
  | _ =>
    let ctx := recursive_context 0 defs in
    forallb (fun d =>
      guarded_definition ds d &&
      check_nested_using ds 1 [] [] d.(B.dtype) &&
      check_nested_using ds 1 ctx (major_arguments 0 d Unknown) d.(B.dbody)) defs
  end.

End CheckNested.

Definition check_nested := check_nested_using false.
Definition nested_structural_fix_guard := nested_structural_fix_guard_using false.
Definition nested_list_fix_guard := nested_structural_fix_guard_using true.

Lemma recursive_call_descends ds depth ctx args n origin arg :
  nth n ctx Unknown = Recursive origin arg ->
  check_nested ds depth ctx args (Ast.tRel n) = true ->
  exists roots strict, nth arg args Unknown = Subterm roots strict /\ In origin strict.
Proof.
  intros ref check. cbn in check. rewrite ref in check.
  destruct (nth arg args Unknown) as [|roots strict|? ?|? ?] eqn:actual; try discriminate.
  apply existsb_exists in check as [id [present eq]].
  apply Nat.eqb_eq in eq. subst id. now exists roots, strict.
Qed.

(** The erased guard shares the relevance check between direct and nested
    recursion. A recursive call accepted by the nested worker has a strict
    origin mark. [TemplateNestedStructuralGuardBoundary] proves that
    this does not imply the obligations of [structural_guard_checker]. *)
Definition nested_structural_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ ds is_cofix _ defs =>
      if is_cofix then false
      else template_fix_relevance_uniform defs &&
        (template_structural_fix_guard ds defs || nested_structural_fix_guard ds defs) |}.

(** No new origin can be manufactured by a step. Even an authentic
    eliminator must be applied to a list with known provenance. *)
Lemma list_fold_head_origin ds ctx f xs roots strict :
  list_fold_head ds ctx f xs = Subterm roots strict ->
  exists parents children, observe ds ctx xs = Subterm parents children /\
    roots = [] /\ strict = parents ++ children.
Proof.
  unfold list_fold_head.
  destruct f; try discriminate.
  repeat match goal with
  | |- context [match ?x with _ => _ end] =>
      lazymatch x with
      | branch_slots _ _ _ _ _ => fail
      | _ => destruct x eqn:?; try discriminate
      end
  end.
  unfold branch_slots.
  assert (missing : forall n,
    list_fields (repeat Unknown n) <> Subterm roots strict).
  { intros [|[|[|n]]]; discriminate. }
  destruct (known_inductive _ _) as [[? body]|]; [ | intros H; now apply missing in H ].
  destruct (nth_error _ _) as [ctor|]; [ | intros H; now apply missing in H ].
  destruct (Nat.eqb _ _); [ | intros H; now apply missing in H ].
  destruct (E.cstr_args ctor) as [|x [|y [|z zs]]]; try discriminate.
  cbn [map]. destruct (B.decl_body x); try discriminate.
  unfold field_slot. destruct (observe ds ctx xs); cbn [strict_slot]; try discriminate.
  destruct (field_arity (B.decl_type x)); try discriminate.
  destruct (B.decl_body y); try discriminate.
  destruct (field_arity (B.decl_type y));
    intros H; inversion H. eauto.
Qed.
