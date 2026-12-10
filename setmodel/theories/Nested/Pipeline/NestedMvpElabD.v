(* Distributed under the terms of the MIT license. *)
(** * Run 79: a variant of the untrusted elaborator for the [type_Case] binder

    The constructor [type_Case] of [typing] (constructor 9 of the real
    elaborated block) passes a lambda [fun (Σ : global_env_ext) (Γ : context)
    ... => typing Σ Γ ...] to the parameter of [case_branch_typing] whose
    declared type is [global_env_ext -> list (context_decl term) -> ...].  The
    source has [context] in the lambda and the unfolded [list context_decl]
    in the parameter: both are real binder domains (not annotation slots),
    and Rocq accepts the term by one delta step of [context].  The checker
    compares the two products structurally (no delta under a product) and
    refuses the argument (probe r79 Q2-Q5).

    [mvp_elabd_coerce] is [mvp_elab_coerce] of [NestedMvpElab.v] with one
    more lambda case: when the expected domain [A'] is the head delta reduct
    [mvp_elabd_hd A] of the lambda's domain [A], the lambda takes [A'].  The
    rest of the pass ([mvp_elabd_tm], ..., [mvp_elabd_block]) is a copy of
    [NestedMvpElab.v] calling it ([mvp_elabd_hd] is moved before the
    coercion).

    This changes a binder domain, which the pin [mvp_pin_erase] keeps: the
    pin lemmas of [NestedMvpElab.v] do not hold for this variant (it is the
    same program up to delta in binder domains, not up to annotations).
    That is why it is a separate file and the original elaborator, its pin
    lemmas and the live gate are unchanged.  Nothing depends on this file;
    its output is untrusted and checked like any other block.
    Total and structural, no fuel. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICCases.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpReannot NestedMvpElab.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICAst PCUICEnvironment.

(** ** The pass *)
Section Elab.
Context (lk : kername -> option global_decl).

(** Run 46 (R-El1): the head step used when the computed type of a function
    is not syntactically a product (a constant applied to arguments whose
    body is a product under lambdas, as [UnivSubst A := Instance.t -> A -> A]
    for the type of [subst_instance_sort]): the delta step of the head
    constant of the spine, then one beta step per argument of the spine.  It
    is the reduct [mvp_dbn] of the gate computes ([NestedMvpConvD]), without
    its checks: the output of the pass is untrusted and the gate checks it.
    Structural, no fuel; at the root of the type only, and once (a type
    that needs two unfoldings, or an unfolding under a lift, keeps the
    input annotation as before). *)
Fixpoint mvp_elabd_hd (T : term) {struct T} : option term :=
  match T with
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) => option_map (subst_instance u) cb.(cst_body)
    | _ => None
    end
  | tApp _ _ _ _ _ f a =>
    match mvp_elabd_hd f with
    | Some (tLambda _ _ _ _ _ t) => Some (t {0 := a})
    | _ => None
    end
  | _ => None
  end.

(** [mvp_elabd_coerce t T E]: the term [t], of computed type [T] when one is
    known, at the expected type [E]. *)
Fixpoint mvp_elabd_coerce (t : term) (T : option term) (E : term) {struct t} : term :=
  match t, E with
  (* run 25: when the expected domain is the lambda's domain under lifts,
     the lambda takes the lifted domain (only a [tUp] is inserted; its
     variable is read at the bare domain by [type_Lower]). *)
  | tLambda na sA sB A B b, tProd _ sA' sB' A' B' =>
    if negb (A' == A) && (mvp_strip_up A' == A) then tLambda na sA' sB' A' B' (mvp_elabd_coerce b (Some B) B')
    (* run 79 (D variant): the expected domain is the head delta reduct of
       the lambda's domain (a [context] binder at a [list context_decl]
       parameter): the lambda takes the expected domain. *)
    else if negb (A' == A) && (mvp_elabd_hd A == Some A') then tLambda na sA' sB' A' B' (mvp_elabd_coerce b (Some B) B')
    else tLambda na sA sB' A B' (mvp_elabd_coerce b (Some B) B')
  | _, _ =>
    match T with
    | Some T0 =>
      if T0 == E then t
      else if mvp_strip_up T0 == mvp_strip_up E then t
      else match T0, E with
           | tSort b, tSort a => if b == a then t else tUp b a t
           (* run 35: a type used at a lifted sort (the expected type is a
              sort under lifts, e.g. the instance [Up (Type a)] of a type
              parameter of a constant): the type is lifted to that sort and
              read at the lifted sort by [type_Raise]. *)
           | tSort b, tUp _ _ E0 =>
             match mvp_strip_up E0 with
             | tSort a => tUp b a t
             | _ => t
             end
           (* run 23 (ruling 2): an arity used at its lift along [arity_up] *)
           | tProd _ _ _ _ _, tProd _ _ _ _ _ =>
             match arity_concl E with
             | Some a => if arity_up T0 a == E then tUpA T0 a t else mvp_elab_eta t T0 E
             | None => mvp_elab_eta t T0 E
             end
           | _, _ => t
           end
    | None => t
    end
  end.

(** The arguments of a declared head against its telescope (outermost
    binder first): each argument is coerced to the type of its binder, in
    which the previous arguments are substituted.  A telescope with a
    let-binding, or of another length, leaves the arguments alone. *)
Fixpoint mvp_elabd_args (rs : list (term × option term)) (Δ : context) {struct rs} : list term :=
  match rs, Δ with
  | r :: rs', d :: Δ' =>
    match d.(decl_body) with
    | None =>
      let c := mvp_elabd_coerce r.1 r.2 d.(decl_type) in
      c :: mvp_elabd_args rs' (subst_telescope [c] 0 Δ')
    | Some _ => map fst rs
    end
  | _, _ => map fst rs
  end.

Definition mvp_elabd_ind_tele (ind : inductive) (u : Instance.t) : option context :=
  match lk ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    option_map (fun idecl => List.rev (ind_telescope mdecl idecl u))
      (nth_error mdecl.(ind_bodies) ind.(inductive_ind))
  | _ => None
  end.

Definition mvp_elabd_ctor_tele (ind : inductive) (c : nat) (u : Instance.t) : option context :=
  match lk ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
    | Some idecl =>
      option_map (fun cdecl => List.rev (cstr_telescope ind mdecl cdecl u)) (nth_error idecl.(ind_ctors) c)
    | None => None
    end
  | _ => None
  end.

Definition mvp_elabd_head_args (Δ : option context) (rs : list (term × option term)) : list term :=
  match Δ with
  | Some Δ => mvp_elabd_args rs Δ
  | None => map fst rs
  end.

(** The type of a function as the application case reads it: itself when it
    is a product (or when the head step gives no product), its head reduct
    when that is a product. *)
Definition mvp_elabd_fun_type (T : option term) : option term :=
  match T with
  | Some (tProd _ _ _ _ _) => T
  | Some T0 =>
    match mvp_elabd_hd T0 with
    | Some (tProd na s1 s2 A B) => Some (tProd na s1 s2 A B)
    | _ => T
    end
  | None => None
  end.

Lemma mvp_elabd_fun_type_prod na s1 s2 A B :
  mvp_elabd_fun_type (Some (tProd na s1 s2 A B)) = Some (tProd na s1 s2 A B).
Proof. reflexivity. Qed.

(** [mvp_elabd_tm Γ t] is the elaborated term and its type, when one is
    computed.  Structural recursion, no fuel. *)
Fixpoint mvp_elabd_tm (Γ : context) (t : term) {struct t} : term × option term :=
  match t with
  | tProd na sA sB A B =>
    let rA := mvp_elabd_tm Γ A in
    let sA' := ra_sort rA.2 sA in
    let rB := mvp_elabd_tm (Γ ,, vass na sA' rA.1) B in
    let sB' := ra_sort rB.2 sB in
    (tProd na sA' sB' rA.1 rB.1, Some (tSort (Sort.sort_of_product sA' sB')))
  | tLambda na sA sB A B b =>
    let rA := mvp_elabd_tm Γ A in
    let sA' := ra_sort rA.2 sA in
    let Γ' := Γ ,, vass na sA' rA.1 in
    let rb := mvp_elabd_tm Γ' b in
    let B' := match rb.2 with Some T => T | None => B end in
    let sB' := ra_sort (mvp_type_of lk Γ' B') sB in
    (tLambda na sA' sB' rA.1 B' rb.1, Some (tProd na sA' sB' rA.1 B'))
  | tLetIn na sB b B t T =>
    let rb := mvp_elabd_tm Γ b in
    let rB := mvp_elabd_tm Γ B in
    let sB' := ra_sort rB.2 sB in
    let rt := mvp_elabd_tm (Γ ,, vdef na sB' rb.1 rB.1) t in
    let T' := match rt.2 with Some T0 => T0 | None => T end in
    (tLetIn na sB' rb.1 rB.1 rt.1 T', Some (T' {0 := rb.1}))
  | tApp na sA sB A B f a =>
    let rf := mvp_elabd_tm Γ f in
    let ra := mvp_elabd_tm Γ a in
    match mvp_elabd_fun_type rf.2 with
    | Some (tProd na' sA' sB' A' B') =>
      let c := mvp_elabd_coerce ra.1 ra.2 A' in
      (tApp na' sA' sB' A' B' rf.1 c, Some (B' {0 := c}))
    | _ => (tApp na sA sB A B rf.1 ra.1, Some (B {0 := ra.1}))
    end
  | tInd ind u args =>
    let t' := tInd ind u (mvp_elabd_head_args (mvp_elabd_ind_tele ind u) (map (mvp_elabd_tm Γ) args)) in
    (t', mvp_type_of lk Γ t')
  | tConstruct ind c u args =>
    let t' := tConstruct ind c u
      (mvp_elabd_head_args (mvp_elabd_ctor_tele ind c u) (map (mvp_elabd_tm Γ) args)) in
    (t', mvp_type_of lk Γ t')
  | tUp s s' A => (tUp s s' (mvp_elabd_tm Γ A).1, Some (tSort s'))
  (* run 25: a [match] is entered (scrutinee, and each branch body in the
     context extended by its instantiated branch context); its type is not
     computed. *)
  | tCase ci p c brs =>
    (tCase ci p (mvp_elabd_tm Γ c).1
       (map (fun br => {| bcontext := br.(bcontext);
                          bbody := (mvp_elabd_tm (Γ ,,, inst_case_branch_context p br) br.(bbody)).1 |}) brs),
     None)
  | t => (t, mvp_type_of lk Γ t)
  end.

(** The type of a declaration is a type: its sort is read, never coerced. *)
Definition mvp_elabd_decl (Γ : context) (d : context_decl) : context_decl :=
  let r := mvp_elabd_tm Γ d.(decl_type) in
  {| decl_name := d.(decl_name);
     decl_body := option_map (fun b => (mvp_elabd_tm Γ b).1) d.(decl_body);
     decl_type := r.1; decl_sort := ra_sort r.2 d.(decl_sort) |}.

(** A telescope [Δ] over [Γ] (innermost declaration first). *)
Fixpoint mvp_elabd_ctx (Γ : context) (Δ : context) {struct Δ} : context :=
  match Δ with
  | [] => []
  | d :: Δ' => let Δ'' := mvp_elabd_ctx Γ Δ' in mvp_elabd_decl (Γ ,,, Δ'') d :: Δ''
  end.

Definition mvp_elabd_arity (pars : context) (b : one_inductive_body) : one_inductive_body :=
  let r := mvp_elabd_tm [] b.(ind_type) in
  {| ind_name := b.(ind_name); ind_indices := mvp_elabd_ctx pars b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := r.1; ind_type_sort := ra_sort r.2 b.(ind_type_sort);
     ind_kelim := b.(ind_kelim); ind_ctors := b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

(** The indices of the result are coerced to the index telescope [idx] of
    the body (a context over the parameters, moved under the fields). *)
Definition mvp_elabd_ctor (pars idx : context) (c : constructor_body) : constructor_body :=
  let args := mvp_elabd_ctx pars c.(cstr_args) in
  {| cstr_name := c.(cstr_name); cstr_args := args;
     cstr_indices := mvp_elabd_args (map (mvp_elabd_tm (pars ,,, args)) c.(cstr_indices))
                       (List.rev (lift_context #|args| 0 idx));
     cstr_type := (mvp_elabd_tm [] c.(cstr_type)).1; cstr_arity := c.(cstr_arity) |}.

Definition mvp_elabd_ctors (pars : context) (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort);
     ind_kelim := b.(ind_kelim); ind_ctors := map (mvp_elabd_ctor pars b.(ind_indices)) b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

End Elab.

(** A block.  Its constructors name the block by [tInd] nodes, so they are
    elaborated with the block's own elaborated arities in the lookup. *)
Definition mvp_elabd_block (lk : kername -> option global_decl) (kn : kername)
  (md : mutual_inductive_body) : mutual_inductive_body :=
  let pars := mvp_elabd_ctx lk [] md.(ind_params) in
  let ar := map (mvp_elabd_arity lk pars) md.(ind_bodies) in
  let md1 :=
    {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
       ind_params := pars; ind_bodies := ar;
       ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |} in
  let lk' := fun k => if k == kn then Some (InductiveDecl md1) else lk k in
  {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
     ind_params := pars; ind_bodies := map (mvp_elabd_ctors lk' pars) ar;
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

