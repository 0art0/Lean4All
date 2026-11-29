(* Distributed under the terms of the MIT license. *)
(** * An untrusted elaborator inserting universe lifts (E2 stage 4)

    The typing of the annotated syntax has no cumulativity: a term of type
    [tSort b] is used at [tSort a] only through an explicit lift
    [tUp b a t].  The blocks produced by the translation of a Rocq
    development carry no lift.  This file inserts them.

    [mvp_elab_tm] is the re-annotation pass [mvp_reannot_tm] of
    [NestedMvpReannot.v] with one more step, [mvp_elab_coerce], at the
    positions where an expected type is known: the argument of an
    application (against the domain read on the type of the function) and
    the arguments of [tInd] and [tConstruct] nodes (against the telescope of
    the declaration).  [mvp_elab_coerce t T E], for a term [t] of computed
    type [T] used at the expected type [E]:

    - goes under the binder when [t] is a lambda and [E] a product (the
      codomain annotation becomes the expected one);
    - keeps [t] when [T] and [E] are equal, or equal up to their outer lifts;
    - gives [tUp b a t] when [T] is [tSort b], [E] is [tSort a] and
      [b <> a]: a lift from a sort to the same sort is never emitted;
    - run 117: eta-expands a function [t] that is not a lambda when [E]
      is a product whose domain is the domain of [T] under lifts
      ([mvp_elab_eta] of [NestedMvpElabEta.v]: the binder takes the
      expected domain and the body [t x] is coerced to the expected
      codomain), the form a lambda [fun x => t x] gets at the same place;
    - keeps [t] otherwise.

    Everything here is total and structural, without fuel.

    Nothing of the gate nor of any theorem depends on this file: the pass is
    not trusted, and the gate checks its output like any other block.  What
    is proved is the pin: the pass changes nothing but annotations and
    lifts and, since run 117, eta-expansions ([mvp_pin_erase] of
    [NestedMvpElabEta.v], which overwrites the annotation slots, removes
    the lifts and contracts the eta-redexes, is invariant: [mvp_elab_tm_pin],
    [mvp_elab_block_pin], [mvp_elab_env_pin]).  The boolean [mvp_pin_blockb]
    is the same comparison between two given blocks; it is the check used
    by the tests.  [mvp_ups]/[mvp_block_ups] collect the lifts of a term and
    of a block, as the candidate pairs of the lift oracle. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICCases.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpReannot.
From MetaRocq.SetModel Require Export NestedMvpElabEta.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICAst PCUICEnvironment.

(** ** The pin: erasure of the annotation slots and of the lifts

    Run 117: the erasure [mvp_pin_erase] is defined in
    [NestedMvpElabEta.v]; the name is kept here. *)
Notation mvp_pin_erase := NestedMvpElabEta.mvp_pin_erase (only parsing).

Definition mvp_pin_decl (d : context_decl) : context_decl :=
  {| decl_name := d.(decl_name); decl_body := option_map mvp_pin_erase d.(decl_body);
     decl_type := mvp_pin_erase d.(decl_type); decl_sort := ae_sort |}.

Definition mvp_pin_ctor (c : constructor_body) : constructor_body :=
  {| cstr_name := c.(cstr_name); cstr_args := map mvp_pin_decl c.(cstr_args);
     cstr_indices := map mvp_pin_erase c.(cstr_indices); cstr_type := mvp_pin_erase c.(cstr_type);
     cstr_arity := c.(cstr_arity) |}.

(** Run 120 (D119-1): the type and the sort of a projection are derived
    from the constructor argument it names ([on_proj]); the pin keeps its
    name and its relevance. *)
Definition mvp_pin_proj (p : projection_body) : projection_body :=
  {| proj_name := p.(proj_name); proj_relevance := p.(proj_relevance);
     proj_type := mvp_pin_dummy; proj_sort := ae_sort |}.

Definition mvp_pin_body (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := map mvp_pin_decl b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := mvp_pin_erase b.(ind_type); ind_type_sort := ae_sort;
     ind_kelim := b.(ind_kelim); ind_ctors := map mvp_pin_ctor b.(ind_ctors);
     ind_projs := map mvp_pin_proj b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

Definition mvp_pin_block (md : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
     ind_params := map mvp_pin_decl md.(ind_params);
     ind_bodies := map mvp_pin_body md.(ind_bodies);
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

Definition mvp_pin_gdecl (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl
    {| cst_type := mvp_pin_erase cb.(cst_type); cst_body := option_map mvp_pin_erase cb.(cst_body);
       cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance); cst_quot := cb.(cst_quot);
       cst_height := cb.(cst_height); cst_abbrev := cb.(cst_abbrev) |}
  | InductiveDecl md => InductiveDecl (mvp_pin_block md)
  end.

Definition mvp_pin_env (ds : global_declarations) : global_declarations :=
  map (fun d => (d.1, mvp_pin_gdecl d.2)) ds.

(** The boolean pins: the same declaration up to annotations and lifts. *)
Definition mvp_pin_blockb (md md' : mutual_inductive_body) : bool := mvp_pin_block md == mvp_pin_block md'.
Definition mvp_pin_envb (ds ds' : global_declarations) : bool := mvp_pin_env ds == mvp_pin_env ds'.

(** ** The lifts of a term *)
Fixpoint mvp_ups (t : term) : list (Sort.t × Sort.t) :=
  match t with
  | tProd _ _ _ A B => mvp_ups A ++ mvp_ups B
  | tLambda _ _ _ A B b => mvp_ups A ++ mvp_ups B ++ mvp_ups b
  | tLetIn _ _ b B t T => mvp_ups b ++ mvp_ups B ++ mvp_ups t ++ mvp_ups T
  | tApp _ _ _ A B f a => mvp_ups A ++ mvp_ups B ++ mvp_ups f ++ mvp_ups a
  | tInd _ _ args => flat_map mvp_ups args
  | tConstruct _ _ _ args => flat_map mvp_ups args
  | tUp s s' A => (s, s') :: mvp_ups A
  | tUpA _ _ f => mvp_ups f
  | _ => []
  end.

(** Run 23: the arity lifts [tUpA] inserted by [mvp_elab_coerce]. *)
Fixpoint mvp_upas (t : term) : nat :=
  match t with
  | tProd _ _ _ A B => mvp_upas A + mvp_upas B
  | tLambda _ _ _ A B b => mvp_upas A + mvp_upas B + mvp_upas b
  | tLetIn _ _ b B t T => mvp_upas b + mvp_upas B + mvp_upas t + mvp_upas T
  | tApp _ _ _ A B f a => mvp_upas A + mvp_upas B + mvp_upas f + mvp_upas a
  | tInd _ _ args => fold_right (fun a n => mvp_upas a + n) 0 args
  | tConstruct _ _ _ args => fold_right (fun a n => mvp_upas a + n) 0 args
  | tUp _ _ A => mvp_upas A
  | tUpA _ _ f => S (mvp_upas f)
  | _ => 0
  end.

Definition mvp_ctx_ups (Δ : context) : list (Sort.t × Sort.t) :=
  flat_map (fun d => mvp_ups d.(decl_type) ++ match d.(decl_body) with Some b => mvp_ups b | None => [] end) Δ.

Definition mvp_block_ups (md : mutual_inductive_body) : list (Sort.t × Sort.t) :=
  mvp_ctx_ups md.(ind_params)
  ++ flat_map (fun b => mvp_ctx_ups b.(ind_indices)
       ++ flat_map (fun c => mvp_ctx_ups c.(cstr_args) ++ flat_map mvp_ups c.(cstr_indices)) b.(ind_ctors))
     md.(ind_bodies).

Definition mvp_gdecl_ups (d : global_decl) : list (Sort.t × Sort.t) :=
  match d with
  | ConstantDecl cb => mvp_ups cb.(cst_type)
  | InductiveDecl md => mvp_block_ups md
  end.

Definition mvp_env_ups (ds : global_declarations) : list (Sort.t × Sort.t) :=
  flat_map (fun d => mvp_gdecl_ups d.2) ds.

(** The lifts from a sort to itself: the pass emits none. *)
Definition mvp_ups_trivial (l : list (Sort.t × Sort.t)) : nat := #|filter (fun p => p.1 == p.2) l|.

(** ** The pass *)
Section Elab.
Context (lk : kername -> option global_decl).

(** [mvp_elab_coerce t T E]: the term [t], of computed type [T] when one is
    known, at the expected type [E]. *)
Fixpoint mvp_elab_coerce (t : term) (T : option term) (E : term) {struct t} : term :=
  match t, E with
  (* run 25: when the expected domain is the lambda's domain under lifts,
     the lambda takes the lifted domain (only a [tUp] is inserted; its
     variable is read at the bare domain by [type_Lower]). *)
  | tLambda na sA sB A B b, tProd _ sA' sB' A' B' =>
    if negb (A' == A) && (mvp_strip_up A' == A) then tLambda na sA' sB' A' B' (mvp_elab_coerce b (Some B) B')
    else tLambda na sA sB' A B' (mvp_elab_coerce b (Some B) B')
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
             (* run 117 (D116-1): otherwise the eta step, when the domains
                agree up to their lifts *)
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
Fixpoint mvp_elab_args (rs : list (term × option term)) (Δ : context) {struct rs} : list term :=
  match rs, Δ with
  | r :: rs', d :: Δ' =>
    match d.(decl_body) with
    | None =>
      let c := mvp_elab_coerce r.1 r.2 d.(decl_type) in
      c :: mvp_elab_args rs' (subst_telescope [c] 0 Δ')
    | Some _ => map fst rs
    end
  | _, _ => map fst rs
  end.

Definition mvp_elab_ind_tele (ind : inductive) (u : Instance.t) : option context :=
  match lk ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    option_map (fun idecl => List.rev (ind_telescope mdecl idecl u))
      (nth_error mdecl.(ind_bodies) ind.(inductive_ind))
  | _ => None
  end.

Definition mvp_elab_ctor_tele (ind : inductive) (c : nat) (u : Instance.t) : option context :=
  match lk ind.(inductive_mind) with
  | Some (InductiveDecl mdecl) =>
    match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
    | Some idecl =>
      option_map (fun cdecl => List.rev (cstr_telescope ind mdecl cdecl u)) (nth_error idecl.(ind_ctors) c)
    | None => None
    end
  | _ => None
  end.

Definition mvp_elab_head_args (Δ : option context) (rs : list (term × option term)) : list term :=
  match Δ with
  | Some Δ => mvp_elab_args rs Δ
  | None => map fst rs
  end.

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
Fixpoint mvp_elab_hd (T : term) {struct T} : option term :=
  match T with
  | tConst c u =>
    match lk c with
    | Some (ConstantDecl cb) => option_map (subst_instance u) cb.(cst_body)
    | _ => None
    end
  | tApp _ _ _ _ _ f a =>
    match mvp_elab_hd f with
    | Some (tLambda _ _ _ _ _ t) => Some (t {0 := a})
    | _ => None
    end
  | _ => None
  end.

(** The type of a function as the application case reads it: itself when it
    is a product (or when the head step gives no product), its head reduct
    when that is a product. *)
Definition mvp_elab_fun_type (T : option term) : option term :=
  match T with
  | Some (tProd _ _ _ _ _) => T
  | Some T0 =>
    match mvp_elab_hd T0 with
    | Some (tProd na s1 s2 A B) => Some (tProd na s1 s2 A B)
    | _ => T
    end
  | None => None
  end.

Lemma mvp_elab_fun_type_prod na s1 s2 A B :
  mvp_elab_fun_type (Some (tProd na s1 s2 A B)) = Some (tProd na s1 s2 A B).
Proof. reflexivity. Qed.

(** Run 120 (D119-1): the annotation slots of a projection, read on the
    type of its scrutinee: the instance and the parameters of the record
    type, the sort of the field ([proj_sort] at that instance), and the type
    of the projection as [type_Proj] gives it. *)
Definition mvp_elab_proj (p : projection) (c : term) (T : option term)
  : option (((Instance.t × list term) × Sort.t) × term) :=
  match T with
  | Some (tInd ind u args) =>
    if ind == p.(proj_ind) then
      match lk ind.(inductive_mind) with
      | Some (InductiveDecl mdecl) =>
        match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
        | Some idecl =>
          option_map (fun pdecl => (u, args, subst_instance_sort u pdecl.(proj_sort),
                                    subst0 (c :: List.rev args) (subst_instance u pdecl.(proj_type))))
            (nth_error idecl.(ind_projs) p.(proj_arg))
        | None => None
        end
      | _ => None
      end
    else None
  | _ => None
  end.

(** [mvp_elab_tm Γ t] is the elaborated term and its type, when one is
    computed.  Structural recursion, no fuel. *)
Fixpoint mvp_elab_tm (Γ : context) (t : term) {struct t} : term × option term :=
  match t with
  | tProd na sA sB A B =>
    let rA := mvp_elab_tm Γ A in
    let sA' := ra_sort rA.2 sA in
    let rB := mvp_elab_tm (Γ ,, vass na sA' rA.1) B in
    let sB' := ra_sort rB.2 sB in
    (tProd na sA' sB' rA.1 rB.1, Some (tSort (Sort.sort_of_product sA' sB')))
  | tLambda na sA sB A B b =>
    let rA := mvp_elab_tm Γ A in
    let sA' := ra_sort rA.2 sA in
    let Γ' := Γ ,, vass na sA' rA.1 in
    let rb := mvp_elab_tm Γ' b in
    let B' := match rb.2 with Some T => T | None => B end in
    let sB' := ra_sort (mvp_type_of lk Γ' B') sB in
    (tLambda na sA' sB' rA.1 B' rb.1, Some (tProd na sA' sB' rA.1 B'))
  | tLetIn na sB b B t T =>
    let rb := mvp_elab_tm Γ b in
    let rB := mvp_elab_tm Γ B in
    let sB' := ra_sort rB.2 sB in
    let rt := mvp_elab_tm (Γ ,, vdef na sB' rb.1 rB.1) t in
    let T' := match rt.2 with Some T0 => T0 | None => T end in
    (tLetIn na sB' rb.1 rB.1 rt.1 T', Some (T' {0 := rb.1}))
  | tApp na sA sB A B f a =>
    let rf := mvp_elab_tm Γ f in
    let ra := mvp_elab_tm Γ a in
    match mvp_elab_fun_type rf.2 with
    | Some (tProd na' sA' sB' A' B') =>
      let c := mvp_elab_coerce ra.1 ra.2 A' in
      (tApp na' sA' sB' A' B' rf.1 c, Some (B' {0 := c}))
    | _ => (tApp na sA sB A B rf.1 ra.1, Some (B {0 := ra.1}))
    end
  | tInd ind u args =>
    let t' := tInd ind u (mvp_elab_head_args (mvp_elab_ind_tele ind u) (map (mvp_elab_tm Γ) args)) in
    (t', mvp_type_of lk Γ t')
  | tConstruct ind c u args =>
    let t' := tConstruct ind c u
      (mvp_elab_head_args (mvp_elab_ctor_tele ind c u) (map (mvp_elab_tm Γ) args)) in
    (t', mvp_type_of lk Γ t')
  | tUp s s' A => (tUp s s' (mvp_elab_tm Γ A).1, Some (tSort s'))
  (* run 25: a [match] is entered (scrutinee, and each branch body in the
     context extended by its instantiated branch context); its type is not
     computed. *)
  | tCase ci p c brs =>
    (tCase ci p (mvp_elab_tm Γ c).1
       (map (fun br => {| bcontext := br.(bcontext);
                          bbody := (mvp_elab_tm (Γ ,,, inst_case_branch_context p br) br.(bbody)).1 |}) brs),
     None)
  (* run 120 (D119-1): the scrutinee of a projection is entered; when its
     type is a record type with that projection, the slots are written and
     the type of the projection is known. *)
  | tProj p u args s c =>
    let rc := mvp_elab_tm Γ c in
    match mvp_elab_proj p rc.1 rc.2 with
    | Some (u', args', s', T) => (tProj p u' args' s' rc.1, Some T)
    | None => (tProj p u args s rc.1, None)
    end
  | t => (t, mvp_type_of lk Γ t)
  end.

(** The type of a declaration is a type: its sort is read, never coerced. *)
Definition mvp_elab_decl (Γ : context) (d : context_decl) : context_decl :=
  let r := mvp_elab_tm Γ d.(decl_type) in
  {| decl_name := d.(decl_name);
     decl_body := option_map (fun b => (mvp_elab_tm Γ b).1) d.(decl_body);
     decl_type := r.1; decl_sort := ra_sort r.2 d.(decl_sort) |}.

(** A telescope [Δ] over [Γ] (innermost declaration first). *)
Fixpoint mvp_elab_ctx (Γ : context) (Δ : context) {struct Δ} : context :=
  match Δ with
  | [] => []
  | d :: Δ' => let Δ'' := mvp_elab_ctx Γ Δ' in mvp_elab_decl (Γ ,,, Δ'') d :: Δ''
  end.

Definition mvp_elab_arity (pars : context) (b : one_inductive_body) : one_inductive_body :=
  let r := mvp_elab_tm [] b.(ind_type) in
  {| ind_name := b.(ind_name); ind_indices := mvp_elab_ctx pars b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := r.1; ind_type_sort := ra_sort r.2 b.(ind_type_sort);
     ind_kelim := b.(ind_kelim); ind_ctors := b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

(** The indices of the result are coerced to the index telescope [idx] of
    the body (a context over the parameters, moved under the fields). *)
Definition mvp_elab_ctor (pars idx : context) (c : constructor_body) : constructor_body :=
  let args := mvp_elab_ctx pars c.(cstr_args) in
  {| cstr_name := c.(cstr_name); cstr_args := args;
     cstr_indices := mvp_elab_args (map (mvp_elab_tm (pars ,,, args)) c.(cstr_indices))
                       (List.rev (lift_context #|args| 0 idx));
     cstr_type := (mvp_elab_tm [] c.(cstr_type)).1; cstr_arity := c.(cstr_arity) |}.

Definition mvp_elab_ctors (pars : context) (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := b.(ind_indices);
     ind_sort := b.(ind_sort); ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort);
     ind_kelim := b.(ind_kelim); ind_ctors := map (mvp_elab_ctor pars b.(ind_indices)) b.(ind_ctors);
     ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.

End Elab.

(** Run 120 (D119-1): the projections of a record body, rebuilt from the
    (elaborated) arguments of its constructor by the formula of [on_proj]:
    the sort is the sort of the argument, the type is the type of the
    argument with the earlier arguments replaced by annotated projections of
    the record value.  A body without projections is returned as it is. *)
Definition mvp_elab_projs (ind : inductive) (md : mutual_inductive_body) (pars : context)
  (b : one_inductive_body) : list projection_body :=
  match b.(ind_ctors) with
  | [c] =>
    let Γ := smash_context [] (c.(cstr_args) ++ pars) in
    let n := context_assumptions c.(cstr_args) in
    let u := abstract_ind_instance md in
    let params := to_extended_list_k (smash_context [] pars) 1 in
    let sorts := mapi (fun k p => match nth_error Γ (n - S k) with
                                  | Some d => d.(decl_sort) | None => p.(proj_sort) end) b.(ind_projs) in
    mapi (fun k p =>
      match nth_error Γ (n - S k) with
      | Some d => {| proj_name := p.(proj_name); proj_relevance := p.(proj_relevance);
                     proj_type := subst (projs ind md.(ind_npars) u params sorts k) 0 (lift 1 k d.(decl_type));
                     proj_sort := d.(decl_sort) |}
      | None => p
      end) b.(ind_projs)
  | _ => b.(ind_projs)
  end.

Definition mvp_elab_pbody (kn : kername) (md : mutual_inductive_body) (pars : context)
  (i : nat) (b : one_inductive_body) : one_inductive_body :=
  match b.(ind_projs) with
  | [] => b
  | _ =>
    {| ind_name := b.(ind_name); ind_indices := b.(ind_indices);
       ind_sort := b.(ind_sort); ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort);
       ind_kelim := b.(ind_kelim); ind_ctors := b.(ind_ctors);
       ind_projs := mvp_elab_projs {| inductive_mind := kn; inductive_ind := i |} md pars b;
       ind_relevance := b.(ind_relevance) |}
  end.

(** A block.  Its constructors name the block by [tInd] nodes, so they are
    elaborated with the block's own elaborated arities in the lookup. *)
Definition mvp_elab_block (lk : kername -> option global_decl) (kn : kername)
  (md : mutual_inductive_body) : mutual_inductive_body :=
  let pars := mvp_elab_ctx lk [] md.(ind_params) in
  let ar := map (mvp_elab_arity lk pars) md.(ind_bodies) in
  let md1 :=
    {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
       ind_params := pars; ind_bodies := ar;
       ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |} in
  let lk' := fun k => if k == kn then Some (InductiveDecl md1) else lk k in
  {| ind_finite := md.(ind_finite); ind_npars := md.(ind_npars); ind_npars_rec := md.(ind_npars_rec);
     ind_params := pars; ind_bodies := mapi (mvp_elab_pbody kn md pars) (map (mvp_elab_ctors lk' pars) ar);
     ind_universes := md.(ind_universes); ind_variance := md.(ind_variance) |}.

(** The type of a constant is elaborated; its body is left alone (the checks
    of the gate read the types of constants only). *)
Definition mvp_elab_gdecl (lk : kername -> option global_decl) (kn : kername)
  (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl
    {| cst_type := (mvp_elab_tm lk [] cb.(cst_type)).1; cst_body := cb.(cst_body);
       cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance); cst_quot := cb.(cst_quot);
       cst_height := cb.(cst_height); cst_abbrev := cb.(cst_abbrev) |}
  | InductiveDecl md => InductiveDecl (mvp_elab_block lk kn md)
  end.

(** An environment, oldest declaration first: each declaration is elaborated
    with the elaborated older ones in the lookup. *)
Definition mvp_elab_env (ds : global_declarations) : global_declarations :=
  fold_right (fun d acc => (d.1, mvp_elab_gdecl (lookup_global acc) d.1 d.2) :: acc) [] ds.

(** The environment and the block declared on top of it. *)
Definition mvp_elab_decl_in (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :
  global_declarations × mutual_inductive_body :=
  let rest' := mvp_elab_env rest in (rest', mvp_elab_block (lookup_global rest') kn md).

(** ** Bodies of constants (gate gaps after E2, step 2a)

    [mvp_elab_env] leaves the body of a constant alone, so a body that
    passes a type at a smaller sort to a parameter at a larger one has no
    lift, and is not well typed in the calculus with explicit lifts.  The
    conversion checks of the gate unfold constants ([mvp_delta_head]), and
    then compare an inferred type, with lifts, against such a body.  The
    variant below elaborates the body too, in the empty context, and
    coerces it to the elaborated type of the constant.  It is as untrusted
    as the rest of the pass; [mvp_elab_env] is kept unchanged under its
    name. *)
Definition mvp_elab_body (lk : kername -> option global_decl) (ty b : term) : term :=
  let r := mvp_elab_tm lk [] b in mvp_elab_coerce r.1 r.2 ty.

Definition mvp_elab_gdecl_b (lk : kername -> option global_decl) (kn : kername)
  (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb =>
    let ty := (mvp_elab_tm lk [] cb.(cst_type)).1 in
    ConstantDecl
    {| cst_type := ty; cst_body := option_map (mvp_elab_body lk ty) cb.(cst_body);
       cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance); cst_quot := cb.(cst_quot);
       cst_height := cb.(cst_height); cst_abbrev := cb.(cst_abbrev) |}
  | InductiveDecl md => InductiveDecl (mvp_elab_block lk kn md)
  end.

Definition mvp_elab_env_b (ds : global_declarations) : global_declarations :=
  fold_right (fun d acc => (d.1, mvp_elab_gdecl_b (lookup_global acc) d.1 d.2) :: acc) [] ds.

(** The lifts of a declaration, bodies of constants included. *)
Definition mvp_gdecl_ups_b (d : global_decl) : list (Sort.t × Sort.t) :=
  match d with
  | ConstantDecl cb =>
    mvp_ups cb.(cst_type) ++ match cb.(cst_body) with Some b => mvp_ups b | None => [] end
  | InductiveDecl md => mvp_block_ups md
  end.

Definition mvp_env_ups_b (ds : global_declarations) : list (Sort.t × Sort.t) :=
  flat_map (fun d => mvp_gdecl_ups_b d.2) ds.

(** A declaration without the body of its constant: the two passes are
    compared on this projection in the tests. *)
Definition mvp_gdecl_nobody (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl cb => ConstantDecl
    {| cst_type := cb.(cst_type); cst_body := None;
       cst_universes := cb.(cst_universes); cst_relevance := cb.(cst_relevance); cst_quot := cb.(cst_quot);
       cst_height := cb.(cst_height); cst_abbrev := cb.(cst_abbrev) |}
  | InductiveDecl md => InductiveDecl md
  end.

Definition mvp_env_nobody (ds : global_declarations) : global_declarations :=
  map (fun d => (d.1, mvp_gdecl_nobody d.2)) ds.

(** ** The pass changes annotations and lifts only *)
Lemma mvp_pin_erase_strip_up t : mvp_pin_erase (mvp_strip_up t) = mvp_pin_erase t.
Proof. induction t; cbn; try reflexivity. exact IHt. Qed.

Lemma mvp_elab_coerce_pin t : forall T E, mvp_pin_erase (mvp_elab_coerce t T E) = mvp_pin_erase t.
Proof.
  assert (hd : forall t0 T E,
    mvp_pin_erase
      match T with
      | Some T0 =>
        if T0 == E then t0
        else if mvp_strip_up T0 == mvp_strip_up E then t0
        else match T0, E with
             | tSort b, tSort a => if b == a then t0 else tUp b a t0
             | tSort b, tUp _ _ E0 =>
               match mvp_strip_up E0 with
               | tSort a => tUp b a t0
               | _ => t0
               end
             | tProd _ _ _ _ _, tProd _ _ _ _ _ =>
               match arity_concl E with
               | Some a => if arity_up T0 a == E then tUpA T0 a t0 else mvp_elab_eta t0 T0 E
               | None => mvp_elab_eta t0 T0 E
               end
             | _, _ => t0
             end
      | None => t0
      end = mvp_pin_erase t0).
  { intros t0 [T0|] E; [|reflexivity].
    destruct (T0 == E); [reflexivity|].
    destruct (mvp_strip_up T0 == mvp_strip_up E); [reflexivity|].
    destruct T0; try reflexivity; destruct E; try reflexivity.
    - now destruct (_ == _).
    - now destruct (mvp_strip_up _).
    - destruct (arity_concl _); [|apply mvp_elab_eta_pin].
      destruct (_ == _); [reflexivity|apply mvp_elab_eta_pin]. }
  induction t; intros T E; try exact (hd _ T E).
  destruct E; try exact (hd _ T _).
  cbn [mvp_elab_coerce]. match goal with |- context [if ?c then _ else _] => destruct c eqn:e end;
  cbn; rewrite IHt3; [|reflexivity].
  move/andP: e => [_ e]. apply eqb_eq in e. rewrite -e. now rewrite mvp_pin_erase_strip_up.
Qed.

Lemma mvp_elab_args_pin rs : forall Δ, map mvp_pin_erase (mvp_elab_args rs Δ) = map mvp_pin_erase (map fst rs).
Proof.
  induction rs as [|r rs IH]; intros Δ; [reflexivity|].
  destruct Δ as [|d Δ]; [reflexivity|].
  cbn [mvp_elab_args]. destruct (decl_body d); [reflexivity|].
  cbn [map]. now rewrite mvp_elab_coerce_pin IH.
Qed.

Lemma mvp_elab_head_args_pin Δ rs :
  map mvp_pin_erase (mvp_elab_head_args Δ rs) = map mvp_pin_erase (map fst rs).
Proof. destruct Δ; [apply mvp_elab_args_pin|reflexivity]. Qed.

Lemma mvp_elab_tm_pin lk t : forall Γ, mvp_pin_erase (mvp_elab_tm lk Γ t).1 = mvp_pin_erase t.
Proof.
  induction t using term_forall_list_ind; intros Γ; cbn; try reflexivity.
  all: try solve [repeat match goal with H : forall _, mvp_pin_erase _ = _ |- _ => rewrite H; clear H end; reflexivity].
  - match goal with |- context [match ?x with _ => _ end] => destruct x as [[]|] end; cbn;
      rewrite ?mvp_elab_coerce_pin;
      repeat match goal with H : forall _, mvp_pin_erase _ = _ |- _ => rewrite H; clear H end; reflexivity.
  - f_equal. rewrite mvp_elab_head_args_pin !map_map.
    induction X as [|a l ha hl IH]; cbn; [reflexivity|]. now rewrite ha IH.
  - f_equal. rewrite mvp_elab_head_args_pin !map_map.
    induction X as [|a l ha hl IH]; cbn; [reflexivity|]. now rewrite ha IH.
  - f_equal; [match goal with H : forall _, mvp_pin_erase _ = _ |- _ => now rewrite H end|]. rewrite map_map.
    match goal with hb : tCaseBrsProp _ _ |- _ => induction hb as [|br l hbr hl IH] end; cbn; [reflexivity|].
    rewrite IH. f_equal. cbn. now rewrite (snd hbr).
  - destruct mvp_elab_proj as [[[[u' args'] s'] T]|]; cbn;
      match goal with H : forall _, mvp_pin_erase _ = _ |- _ => now rewrite H end.
Qed.

Lemma mvp_elab_decl_pin lk Γ d : mvp_pin_decl (mvp_elab_decl lk Γ d) = mvp_pin_decl d.
Proof.
  rewrite /mvp_pin_decl /mvp_elab_decl /=. rewrite mvp_elab_tm_pin. f_equal.
  destruct (decl_body d); cbn; [|reflexivity]. now rewrite mvp_elab_tm_pin.
Qed.

Lemma mvp_elab_ctx_pin lk Γ Δ : map mvp_pin_decl (mvp_elab_ctx lk Γ Δ) = map mvp_pin_decl Δ.
Proof. induction Δ as [|d Δ IH]; cbn; [reflexivity|]. now rewrite mvp_elab_decl_pin IH. Qed.

Lemma mvp_map_mapi_fix {A B} (f : A -> B) (g : nat -> A -> A) l :
  (forall k x, f (g k x) = f x) -> map f (mapi g l) = map f l.
Proof.
  intros h. rewrite /mapi. generalize 0. induction l as [|a l IH]; intros n; cbn; [reflexivity|].
  now rewrite h IH.
Qed.

Lemma mvp_elab_projs_pin ind md pars b :
  map mvp_pin_proj (mvp_elab_projs ind md pars b) = map mvp_pin_proj b.(ind_projs).
Proof.
  rewrite /mvp_elab_projs. destruct (ind_ctors b) as [|c [|c' cs]]; try reflexivity.
  apply mvp_map_mapi_fix. intros k x. now destruct nth_error.
Qed.

Lemma mvp_elab_pbody_pin kn md pars i b : mvp_pin_body (mvp_elab_pbody kn md pars i b) = mvp_pin_body b.
Proof.
  rewrite /mvp_elab_pbody. destruct (ind_projs b) as [|p ps] eqn:e; [reflexivity|].
  rewrite /mvp_pin_body /=. now rewrite mvp_elab_projs_pin e.
Qed.

Lemma mvp_elab_block_pin lk kn md : mvp_pin_block (mvp_elab_block lk kn md) = mvp_pin_block md.
Proof.
  rewrite /mvp_pin_block /mvp_elab_block /=. rewrite mvp_elab_ctx_pin. f_equal.
  rewrite (mvp_map_mapi_fix _ _ _ (mvp_elab_pbody_pin kn md _)).
  rewrite !map_map. apply map_ext. intros b.
  rewrite /mvp_pin_body /mvp_elab_ctors /mvp_elab_arity /=.
  rewrite mvp_elab_ctx_pin mvp_elab_tm_pin. f_equal.
  rewrite map_map. apply map_ext. intros c.
  rewrite /mvp_pin_ctor /mvp_elab_ctor /=.
  rewrite mvp_elab_ctx_pin mvp_elab_tm_pin. f_equal.
  rewrite mvp_elab_args_pin !map_map. apply map_ext. intros i. apply mvp_elab_tm_pin.
Qed.

Lemma mvp_elab_gdecl_pin lk kn d : mvp_pin_gdecl (mvp_elab_gdecl lk kn d) = mvp_pin_gdecl d.
Proof.
  destruct d as [cb|md]; cbn.
  - now rewrite mvp_elab_tm_pin.
  - now rewrite mvp_elab_block_pin.
Qed.

Lemma mvp_elab_env_pin ds : mvp_pin_env (mvp_elab_env ds) = mvp_pin_env ds.
Proof.
  induction ds as [|d ds IH]; cbn; [reflexivity|]. rewrite mvp_elab_gdecl_pin. f_equal. exact IH.
Qed.

(** The pass keeps the names of an environment, in order. *)
Lemma mvp_elab_env_names ds : map fst (mvp_elab_env ds) = map fst ds.
Proof. induction ds as [|d ds IH]; cbn; [reflexivity|]. now rewrite IH. Qed.

(** The boolean pins hold on the output of the pass. *)
Lemma mvp_elab_block_pinb lk kn md : mvp_pin_blockb (mvp_elab_block lk kn md) md.
Proof. rewrite /mvp_pin_blockb mvp_elab_block_pin. apply eqb_refl. Qed.

Lemma mvp_elab_env_pinb ds : mvp_pin_envb (mvp_elab_env ds) ds.
Proof. rewrite /mvp_pin_envb mvp_elab_env_pin. apply eqb_refl. Qed.

(** The same facts for the pass that elaborates the bodies of constants. *)
Lemma mvp_elab_gdecl_b_pin lk kn d : mvp_pin_gdecl (mvp_elab_gdecl_b lk kn d) = mvp_pin_gdecl d.
Proof.
  destruct d as [cb|md]; cbn.
  - rewrite mvp_elab_tm_pin. destruct (cst_body cb) as [b|]; cbn; [|reflexivity].
    now rewrite /mvp_elab_body mvp_elab_coerce_pin mvp_elab_tm_pin.
  - now rewrite mvp_elab_block_pin.
Qed.

Lemma mvp_elab_env_b_pin ds : mvp_pin_env (mvp_elab_env_b ds) = mvp_pin_env ds.
Proof.
  induction ds as [|d ds IH]; cbn; [reflexivity|]. rewrite mvp_elab_gdecl_b_pin. f_equal. exact IH.
Qed.

Lemma mvp_elab_env_b_names ds : map fst (mvp_elab_env_b ds) = map fst ds.
Proof. induction ds as [|d ds IH]; cbn; [reflexivity|]. now rewrite IH. Qed.

Lemma mvp_elab_env_b_pinb ds : mvp_pin_envb (mvp_elab_env_b ds) ds.
Proof. rewrite /mvp_pin_envb mvp_elab_env_b_pin. apply eqb_refl. Qed.
