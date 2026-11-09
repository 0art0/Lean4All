(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICReflect
     PCUICAnnotationSkeleton PCUICNamelessDef.
From MetaRocq.PCUIC Require Export PCUICFixObligation.
From MetaRocq.PCUIC Require PCUICCumulativitySpec.

(** * Recursor-shaped fixpoints

    This file is REVIEW SURFACE: it says which fixpoints the kernel accepts
    and what the typing rule [type_Fix] asks of their bodies beyond the usual
    premise.

    A block of fixpoints is accepted when every definition has the shape of
    a recursor's minor premises:

    - its type is [forall Δ_fixed Δ_idx (x : tInd ind u (params ++ Δ_idx)) Δ_rest, B'],
      where [params] are the uniform parameters of the inductive block (the
      longest prefix of its parameters at which the recursive arguments of
      its constructors are), and the non-uniform parameters and the indices
      of the inductive are exactly the variables [Δ_idx], [Δ_fixed] being
      the same for every definition of the block; the parameters [params]
      do not mention [Δ_idx], and they, the universe instance [u] and the
      propositionality of [B'] are the same for every definition of the
      block; the codomains of the products over [Δ_fixed Δ_idx x Δ_rest]
      are all propositional when [B'] is, and none otherwise; the binders
      [Δ_idx] have the types of the non-uniform parameters and the indices
      of the inductive at [params] and [u];
    - its body is [fun Δ_fixed Δ_idx x Δ_rest => match x with c ȳ => t_c end],
      with as many binders [Δ_rest] after the recursive argument as there
      are abstractions in front of the [match], the [match] being at the
      parameters [params], followed by the non-uniform parameters among
      [Δ_idx], and the universe instance [u] of the type of [x],
      and its return type propositional exactly when [B'] is;
    - every occurrence of a function [f_k'] of the block in [t_c] is a call
      [f_k' Δ_fixed ī (y b̄) ā] on a recursive argument [y] of the
      constructor (applied to [b̄] when it is a function, as in [Acc]).  The
      arguments [ī] are the non-uniform parameters and the indices of the
      type of [y b̄], the arguments [ā] at the
      positions of [Δ_rest] are free, as for an accumulator, and the
      applications of [f_k'] up to [y b̄] and of [y] to [b̄] are
      propositional exactly when the types of [f_k'] and of [y] say so.

    For such a block, [fix_obligations] computes, for every definition and
    every constructor [c], a typing obligation: the branch [t_c] with each
    such call replaced by an induction hypothesis [ih b̄ ā] is well typed in
    the context [Δ_fixed, Δ_idx, x, Δ_rest, ȳ, ihs], at the type
    [B'[idx := cindices, x := c params ȳ]] of the branch of a match whose
    motive is [fun idx x => B'], [idx] the binders of the indices among
    [Δ_idx], whatever the return type of the [match] itself.  This is the
    typing of the minor premise of a recursor whose motive is
    [fun Δ_idx x => forall Δ_rest, B'], and the typing rule asks for it: an
    induction hypothesis quantifies over [Δ_rest].  The arguments [ī] of a
    call are dropped, as the induction hypothesis is taken at the
    non-uniform parameters and indices of the type of [y b̄], which they
    are.

    The guard reads neither sort nor type annotations nor binder names: it
    runs this check on the nameless annotation skeleton of the block
    ([guard_skeleton_def]) and of the inductive block it recurses on
    ([skeleton_lookup_ind]).  The checks of
    annotations above (propositionality, the types of the binders [Δ_idx],
    the parameters of the [match] and of the calls) are made by
    [fix_obligation_list]: a block that fails them has the single obligation
    [annotation_mismatch], which no derivation satisfies. *)

Module FixShape.

Definition obind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

(** The check reads types as the annotation skeleton does: through the
    lifts, which only record that a type is used at a larger sort.  [strip_up]
    removes the lifts at the head of a type; [strip_up_s] also returns the
    sort of what is under them, [s] being the sort of [t]. *)
Notation strip_up := PCUICCumulativitySpec.strip_up (only parsing).

Fixpoint strip_up_s (t : term) (s : sort) : term * sort :=
  match t with
  | tUp s0 _ A => strip_up_s A s0
  | _ => (t, s)
  end.

Lemma strip_up_s_fst t s : (strip_up_s t s).1 = strip_up t.
Proof. induction t in s |- *; cbn; auto. Qed.

Lemma strip_up_idem t : strip_up (strip_up t) = strip_up t.
Proof. induction t; cbn; auto. Qed.

(** [strip_prods n t]: the [n] outermost products of [t], innermost first. *)
Fixpoint strip_prods (n : nat) (t : term) : option (context * term) :=
  match n with
  | 0 => Some ([], t)
  | S n =>
    match strip_up t with
    | tProd na sA _ A B =>
      obind (strip_prods n B) (fun '(Δ, T) => Some (Δ ++ [vass na sA A], T))
    | _ => None
    end
  end.

(** [strip_lambdas n t]: the body under the [n] outermost abstractions. *)
Fixpoint strip_lambdas (n : nat) (t : term) : option term :=
  match n, t with
  | 0, _ => Some t
  | S n, tLambda _ _ _ _ _ b => strip_lambdas n b
  | _, _ => None
  end.

(** All the products of a type, innermost first, with the remaining type and
    the sort of the innermost codomain ([s] if there is no product). *)
Fixpoint strip_prods_s (n : nat) (t : term) (s : sort) : option (context * term * sort) :=
  match n with
  | 0 => Some ([], t, s)
  | S n =>
    match strip_up t with
    | tProd na sA sB A B =>
      obind (strip_prods_s n B sB) (fun '(Δ, T, s') => Some (Δ ++ [vass na sA A], T, s'))
    | _ => None
    end
  end.

(** All the products of a type, innermost first, with the remaining type and
    the sort of the innermost codomain ([s] if there is no product). *)
Fixpoint decompose_prods (t : term) (s : sort) : context * term * sort :=
  match t with
  | tProd na sA sB A B =>
    let '(Δ, T, s') := decompose_prods B sB in (Δ ++ [vass na sA A], T, s')
  | tUp s0 _ A => decompose_prods A s0
  | _ => ([], t, s)
  end.

(** ** The shape of a definition *)

Record fix_def_shape := mk_fix_def_shape
  { fs_ind : inductive;
    fs_nfixed : nat;            (* #|Δ_fixed| *)
    fs_nidx : nat;              (* #|Δ_idx| *)
    fs_nup : nat;               (* the number of uniform parameters *)
    fs_nidxT : nat;             (* the number of indices, the innermost of Δ_idx *)
    fs_fixed : context;         (* Δ_fixed *)
    fs_tele : context;          (* Δ_fixed, Δ_idx and x, innermost first *)
    fs_rest : context;          (* Δ_rest, innermost first, under [fs_tele] *)
    fs_B : term;                (* the type of the body under [fs_tele] *)
    fs_sB : sort;               (* the sort of [fs_B] *)
    fs_pars : list term;        (* the parameters of the type of x, under [fs_tele] and [fs_rest] *)
    fs_fpars : list term;       (* the uniform ones, under [Δ_fixed] only *)
    fs_u : Instance.t;          (* its universe instance *)
    fs_core : term;             (* B', under [fs_tele] and [fs_rest] *)
    fs_score : sort;            (* the sort of [fs_core] *)
    fs_ci : case_info;
    fs_p : predicate term;
    fs_brs : list (branch term) }.

(** The abstractions in front of a term, and what is under them. *)
Fixpoint peel_lambdas (t : term) : nat * term :=
  match t with
  | tLambda _ _ _ _ _ b => let '(n, c) := peel_lambdas b in (S n, c)
  | _ => (0, t)
  end.

(** The first [m] products of a type, each into a proposition. *)
Fixpoint proprods (m : nat) (t : term) : bool :=
  match m with
  | 0 => true
  | S m =>
    match strip_up t with
    | tProd _ _ s2 _ B => Sort.is_propositional s2 && proprods m B
    | _ => false
    end
  end.

(** The first [m] products of a type, each into a type. *)
Fixpoint relprods (m : nat) (t : term) : bool :=
  match m with
  | 0 => true
  | S m =>
    match strip_up t with
    | tProd _ _ s2 _ B => negb (Sort.is_propositional s2) && relprods m B
    | _ => false
    end
  end.

(** The first [m] products of a type, each into a proposition if [b], into a
    type otherwise. *)
Definition sorted_prods (b : bool) (m : nat) (t : term) : bool :=
  if b then proprods m t else relprods m t.

(** ** Uniform parameters *)

(** The recursive arguments of the constructors of the inductive block
    [kn] are at the [P] outermost parameters of the block: an induction
    hypothesis is taken at the parameters of the match. *)
Definition recarg_prefix_ok (P : nat) (kn : kername) (mdecl : mutual_inductive_body)
    (cdecl : constructor_body) (q : nat) : bool :=
  match nth_error cdecl.(cstr_args) q with
  | Some dd =>
    match dd.(decl_body), decompose_prods dd.(decl_type) sProp with
    | None, (Δd, tInd ind' _ args', _) =>
      if kn == ind'.(inductive_mind) then
        map strip_up (firstn P args') ==
          firstn P (to_extended_list_k mdecl.(ind_params) (#|Δd| + (#|cdecl.(cstr_args)| - S q)))
      else true
    | _, _ => true
    end
  | None => true
  end.

Definition recargs_prefix_ok (P : nat) (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (fun cdecl =>
    forallb (recarg_prefix_ok P kn mdecl cdecl) (seq 0 #|cdecl.(cstr_args)|)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Fixpoint uniform_prefix_from (P : nat) (kn : kername) (mdecl : mutual_inductive_body) : nat :=
  match P with
  | 0 => 0
  | S P' => if recargs_prefix_ok (S P') kn mdecl then S P' else uniform_prefix_from P' kn mdecl
  end.

(** The number of uniform parameters of the block [kn]: the longest prefix
    of its parameters at which its recursive arguments are.  The others are
    non-uniform: a definition on the block takes them as it takes the
    indices. *)
Definition uniform_prefix (kn : kername) (mdecl : mutual_inductive_body) : nat :=
  uniform_prefix_from mdecl.(ind_npars) kn mdecl.

Lemma uniform_prefix_from_le P kn mdecl : uniform_prefix_from P kn mdecl <= P.
Proof.
  induction P as [|P IH]; cbn; [constructor|].
  destruct (recargs_prefix_ok (S P) kn mdecl); [constructor|]. now apply le_S.
Qed.

Lemma uniform_prefix_le kn mdecl : uniform_prefix kn mdecl <= mdecl.(ind_npars).
Proof. apply uniform_prefix_from_le. Qed.

Lemma recargs_prefix_ok_0 kn mdecl : recargs_prefix_ok 0 kn mdecl.
Proof.
  unfold recargs_prefix_ok. apply forallb_forall; intros idecl _. apply forallb_forall; intros cdecl _.
  apply forallb_forall; intros q _. unfold recarg_prefix_ok.
  destruct nth_error as [dd|]; [|reflexivity].
  destruct decl_body; [reflexivity|]. destruct decompose_prods as [[Δd []] s]; try reflexivity.
  destruct (kn == _); [|reflexivity]. cbn. apply eqb_refl.
Qed.

Lemma uniform_prefix_from_ok P kn mdecl : recargs_prefix_ok (uniform_prefix_from P kn mdecl) kn mdecl.
Proof.
  induction P as [|P IH]; cbn; [apply recargs_prefix_ok_0|].
  destruct (recargs_prefix_ok (S P) kn mdecl) eqn:e; [exact e|exact IH].
Qed.

Lemma uniform_prefix_ok kn mdecl : recargs_prefix_ok (uniform_prefix kn mdecl) kn mdecl.
Proof. apply uniform_prefix_from_ok. Qed.

(** The [P] outermost parameters of [mdecl], with the [let]s among them,
    and the other parameters, innermost first, which live under the first
    and must be assumptions. *)
Definition uniform_params (mdecl : mutual_inductive_body) (P : nat) : context :=
  skipn (mdecl.(ind_npars) - P) mdecl.(ind_params).

Definition nonuniform_params (mdecl : mutual_inductive_body) (P : nat) : context :=
  firstn (mdecl.(ind_npars) - P) mdecl.(ind_params).

(** The non-uniform parameters followed by the indices of [idecl], under
    the uniform parameters. *)
Definition nu_tele (mdecl : mutual_inductive_body) (idecl : one_inductive_body) (P : nat) : context :=
  nonuniform_params mdecl P ,,, idecl.(ind_indices).

(** The binders [Δ] of the non-uniform parameters and the indices of a
    definition have the types of the telescope [tele] of its inductive
    ([nu_tele]), which has no let-in, at the uniform parameters [Pf], which
    instantiate [uparams], and the universe instance [u], as in the context
    of the predicate of a match. *)
Definition idx_check (Pf : list term) (u : Instance.t) (uparams tele Δ : context) : Prop :=
  Forall (fun d => d.(decl_body) = None) tele /\
  map decl_type Δ = map decl_type (inst_case_context Pf u (expand_lets_ctx uparams tele)).

(** [idx_check] for a definition on [ind] with [P] uniform parameters
    [fpars], which live in [Δ_fixed], and the binders [Δidx].  The
    instantiated telescope is closed under the uniform parameters, as that
    of a well-formed inductive is, so that the check is stable under
    instantiation. *)
Definition indices_ok (mdecl : mutual_inductive_body) (ind : inductive) (u : Instance.t)
    (fpars : list term) (P : nat) (Δidx : context) : bool :=
  match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
  | Some idecl =>
    forallb (fun d => match d.(decl_body) with None => true | Some _ => false end)
      (nu_tele mdecl idecl P) &&
    closedn_ctx #|fpars| (expand_lets_ctx (uniform_params mdecl P) (nu_tele mdecl idecl P)) &&
    (map decl_type Δidx ==
     map decl_type (inst_case_context fpars u
       (expand_lets_ctx (uniform_params mdecl P) (nu_tele mdecl idecl P))))
  | None => false
  end.

(** The terms [l] with the [n] innermost variables removed; meaningful when
    they do not occur, which [def_shape] checks by lifting the result back. *)
Definition lower_list (n : nat) (l : list term) : list term :=
  map (subst (repeat (tRel 0) n) 0) l.

(** The guard reads the global environment through a lookup of inductive
    blocks only: [def_shape_lk] and [fix_obligations_lk] take it as an
    argument [lk], and [def_shape] and [fix_obligations] are their instances
    at the lookup [lookup_ind Σ] of the environment. *)
Definition lookup_ind (Σ : global_env) (kn : kername) : option mutual_inductive_body :=
  match lookup_env Σ kn with Some (InductiveDecl mdecl) => Some mdecl | _ => None end.

Definition def_shape_lk (lk : kername -> option mutual_inductive_body) (d : def sort term) :
    option fix_def_shape :=
  obind (strip_prods d.(rarg) d.(dtype)) (fun '(Δ, T) =>
  match strip_up T with
  | tProd na sA0 sB X B =>
  match strip_up_s X sA0 with
  | (tInd ind u args, sA) =>
    obind (lk ind.(inductive_mind)) (fun mdecl =>
    let npars := mdecl.(ind_npars) in
    let P := uniform_prefix ind.(inductive_mind) mdecl in
    let nidx := #|args| - P in
    if (npars <=? #|args|) && (nidx <=? d.(rarg)) &&
       (map strip_up (skipn P args) == List.rev (map tRel (seq 0 nidx))) then
      obind (strip_lambdas (S d.(rarg)) d.(dbody)) (fun body =>
      let '(nrest, core) := peel_lambdas body in
      obind (strip_prods_s nrest B sB) (fun '(Δr, B', sB') =>
      match core with
      | tCase ci p (tRel i) brs =>
        if (i =? nrest) && (ci.(ci_ind) == ind) then
          let fpars := lower_list nidx (firstn P args) in
          (* the uniform parameters do not mention [Δ_idx], the codomains
             of the products up to [B'] are propositional when [B'] is, and
             the binders [Δ_idx] have the types of the non-uniform
             parameters and the indices *)
          if (map (lift0 nidx) fpars == firstn P args) &&
             sorted_prods (Sort.is_propositional sB') (S d.(rarg) + nrest) d.(dtype) &&
             indices_ok mdecl ind u fpars P (firstn nidx Δ) then
          Some {| fs_ind := ind; fs_nfixed := d.(rarg) - nidx; fs_nidx := nidx;
                  fs_nup := P; fs_nidxT := #|args| - npars;
                  fs_fixed := skipn nidx Δ;
                  fs_tele := vass na sA (tInd ind u args) :: Δ;
                  fs_rest := Δr;
                  fs_B := B; fs_sB := sB;
                  fs_pars := map (lift0 (S nrest)) (firstn npars args);
                  fs_fpars := fpars; fs_u := u;
                  fs_core := B'; fs_score := sB';
                  fs_ci := ci; fs_p := p; fs_brs := brs |}
          else None
        else None
      | _ => None
      end))
    else None)
  | _ => None
  end
  | _ => None
  end).

Definition def_shape (Σ : global_env) : def sort term -> option fix_def_shape :=
  def_shape_lk (lookup_ind Σ).

(** [map_option_out] on the terms of a primitive value. *)
Definition prim_mapo (f : term -> option term) (p : prim_val) : option prim_val :=
  let '(t; m) := p in
  match m in prim_model _ t return option prim_val with
  | primIntModel i => Some (primInt; primIntModel i)
  | primFloatModel x => Some (primFloat; primFloatModel x)
  | primStringModel x => Some (primString; primStringModel x)
  | primArrayModel a =>
    obind (f a.(array_type)) (fun ty => obind (f a.(array_default)) (fun d =>
    obind (map_option_out (map f a.(array_value))) (fun vs =>
      Some (primArray; primArrayModel {| array_universe := a.(array_universe);
        array_type := ty; array_default := d; array_value := vs |}))))
  end.

(** ** Replacing recursive calls

    [abstract] maps a term living in [Γ ,,, fix_context ,,, local] to one
    living in [Γ ,,, local ,,, ihs], where [local] has [nloc] binders and
    [ihs] has [nih]: the functions of the block disappear, and [call]
    decides what an occurrence of one of them, applied to the (already
    abstracted) arguments of the stack, becomes. *)
Section Abstract.
  Context (nloc nfix nih : nat)
    (call : nat (* depth *) -> nat (* definition *) -> list app_annot -> option term).

  Definition abstract_var (k i : nat) : term :=
    if i <? k then tRel i
    else if i <? k + nloc then tRel (i + nih)
    else tRel (i - nfix + nih).

  Fixpoint abstract (k : nat) (stk : list app_annot) (t : term) {struct t} : option term :=
    let ret t' := Some (mkApps t' stk) in
    let abs k := abstract k [] in
    let abs_list k l := map_option_out (map (abs k) l) in
    match t with
    | tRel i =>
      if (k + nloc <=? i) && (i <? k + nloc + nfix)
      then call k (k + nloc + nfix - 1 - i) stk
      else ret (abstract_var k i)
    | tVar _ | tSort _ | tConst _ _ => ret t
    | tUp s s' A => obind (abs k A) (fun A' => ret (tUp s s' A'))
    | tEvar ev args => obind (abs_list k args) (fun args' => ret (tEvar ev args'))
    | tPrim pr => obind (prim_mapo (abs k) pr) (fun pr' => ret (tPrim pr'))
    | tProd na sA sB A B =>
      obind (abs k A) (fun A' => obind (abs (S k) B) (fun B' =>
        ret (tProd na sA sB A' B')))
    | tLambda na sA sB A B b =>
      obind (abs k A) (fun A' => obind (abs (S k) B) (fun B' =>
      obind (abs (S k) b) (fun b' => ret (tLambda na sA sB A' B' b'))))
    | tLetIn na sB b B t T =>
      obind (abs k b) (fun b' => obind (abs k B) (fun B' =>
      obind (abs (S k) t) (fun t' => obind (abs (S k) T) (fun T' =>
        ret (tLetIn na sB b' B' t' T')))))
    | tApp na sA sB A B u v =>
      obind (abs k A) (fun A' => obind (abs (S k) B) (fun B' =>
      obind (abs k v) (fun v' =>
        abstract k (mk_app_annot na sA sB A' B' v' :: stk) u)))
    | tInd ind u args =>
      obind (abs_list k args) (fun args' => ret (tInd ind u args'))
    | tConstruct ind c u args =>
      obind (abs_list k args) (fun args' => ret (tConstruct ind c u args'))
    | tCase ci p c brs =>
      obind (abs_list k p.(pparams)) (fun pars' =>
      obind (abs_list k p.(pindices)) (fun inds' =>
      obind (abs (#|p.(pcontext)| + k) p.(preturn)) (fun ret' =>
      obind (abs k c) (fun c' =>
      obind (map_option_out (map (fun br =>
               obind (abs (#|br.(bcontext)| + k) br.(bbody)) (fun b' =>
                 Some {| bcontext := br.(bcontext); bbody := b' |})) brs)) (fun brs' =>
        ret (tCase ci {| pparams := pars'; pindices := inds'; psort := p.(psort);
                         puinst := p.(puinst); pcontext := p.(pcontext);
                         preturn := ret' |} c' brs'))))))
    | tProj pr u pars s c =>
      obind (abs_list k pars) (fun pars' => obind (abs k c) (fun c' =>
        ret (tProj pr u pars' s c')))
    | tFix mfix idx =>
      obind (map_option_out (map (fun d =>
               obind (abs k d.(dtype)) (fun ty => obind (abs (#|mfix| + k) d.(dbody)) (fun bo =>
                 Some {| dname := d.(dname); dtype := ty; dbody := bo;
                         rarg := d.(rarg); dsort := d.(dsort) |}))) mfix)) (fun mfix' =>
        ret (tFix mfix' idx))
    | tCoFix mfix idx =>
      obind (map_option_out (map (fun d =>
               obind (abs k d.(dtype)) (fun ty => obind (abs (#|mfix| + k) d.(dbody)) (fun bo =>
                 Some {| dname := d.(dname); dtype := ty; dbody := bo;
                         rarg := d.(rarg); dsort := d.(dsort) |}))) mfix)) (fun mfix' =>
        ret (tCoFix mfix' idx))
    end.
End Abstract.

(** No call is allowed. *)
Definition no_call (_ _ : nat) (_ : list app_annot) : option term := None.

(** ** Induction hypotheses

    An induction hypothesis for the recursive argument at position [m] of a
    branch context (counted from the innermost binder) and the definition
    [k'] recursing on its inductive. *)
Record ih_entry := mk_ih_entry
  { ih_pos : nat; ih_def : nat;
    ih_tele : context;   (* the telescope of the arguments of the recursive argument *)
    ih_sort : sort;      (* the sort of [ih_body] *)
    ih_body : term;      (* the result type, under [ih_tele] *)
    ih_idx : list term;  (* the indices of the type of the applied argument, under [ih_tele] *)
    ih_ysort : sort }.   (* the sort of that type *)

Definition ih_type (e : ih_entry) : term := it_mkProd_or_LetIn e.(ih_tele) e.(ih_sort) e.(ih_body).

Definition ih_decl (na : aname) (e : ih_entry) : context_decl :=
  vass na (it_sort_of_prod e.(ih_tele) e.(ih_sort)) (ih_type e).

Section IH.
  Context (kn : kername) (npars : nat) (* the number of uniform parameters *)
    (shapes : list fix_def_shape)
    (nidx : nat) (* #|Δ_idx| of the definition being checked *)
    (nB : nat) (dctx brctx : context).

  (** The induction hypothesis for the argument at position [m] of type
      [forall Δ, tInd i' u' args'] (in the context of the branch before it,
      [sI] the sort of that inductive type) and the definition [k'] of shape
      [sh], given the [q] hypotheses before it: [forall Δ, B[Δ_idx := idx,
      x := y Δ]], [B] the result type of [k']. *)
  Definition ih_entry_for (m q : nat) (Δ : context) (sI : sort) (iT : term)
      (args' : list term) (k' : nat) (sh : fix_def_shape) : ih_entry :=
    let n := #|Δ| + q + m + 1 in
    let Δ' := lift_context (m + 1 + q) 0 Δ in
    let idx' := map (lift (m + 1 + q) #|Δ|) (skipn npars args') in
    let yapp := mkApps (tRel (#|Δ| + q + m))
      (app_spine (lift_context n 0 Δ) sI (lift n #|Δ| iT) (to_extended_list Δ')) in
    let B := subst (yapp :: List.rev idx') 0
      (lift (#|Δ| + q + nB + 1 + nidx) (1 + sh.(fs_nidx)) sh.(fs_B)) in
    mk_ih_entry m k' Δ' sh.(fs_sB) B idx' sI.

  (** One entry per definition of the block on the inductive [ind']. *)
  Fixpoint ih_entries_for (m : nat) (ind' : inductive) (Δ : context) (sI : sort)
      (iT : term) (args' : list term) (k' : nat) (l : list fix_def_shape) (q : nat) :
      list ih_entry :=
    match l with
    | [] => []
    | sh :: l =>
      if sh.(fs_ind) == ind' then
        ih_entry_for m q Δ sI iT args' k' sh ::
        ih_entries_for m ind' Δ sI iT args' (S k') l (S q)
      else ih_entries_for m ind' Δ sI iT args' (S k') l q
    end.

  (** The entries for the argument at position [m], given the [q] induction
      hypotheses before it.  Its declaration [dd] in the constructor says
      whether it is recursive, on which inductive of the block, and how many
      arguments it takes; the types are read off its declaration [decl] in
      the branch context, where they are instantiated with the parameters of
      the match, and must have the same shape. *)
  Definition ih_entries_at (m q : nat) (dd decl : context_decl) : option (list ih_entry) :=
    match dd.(decl_body), decompose_prods dd.(decl_type) sProp with
    | None, (Δd, tInd ind' _ _, _) =>
      if kn == ind'.(inductive_mind) then
        match strip_prods_s #|Δd| decl.(decl_type) sProp with
        | Some (Δ, T, sT) =>
          match strip_up_s T sT with
          | (tInd i' u' args', sI) =>
            (* the recursive argument has the indices the definitions on its
               inductive take; its applications are annotated by its type as
               declared, [T] at [sT], lifts included *)
            if forallb (fun sh => if sh.(fs_ind) == ind' then
                                    sh.(fs_nidx) + npars =? #|args'| else true) shapes
            then Some (ih_entries_for m ind' Δ sT T args' 0 shapes q)
            else None
          | _ => None
          end
        | None => None
        end
      else Some []
    | _, _ => Some []
    end.

  (** The entries of the arguments at positions [m] and up, outermost first. *)
  Fixpoint ih_entries_from (m : nat) (dctx : context) (q : nat) : option (list ih_entry) :=
    match dctx with
    | [] => Some []
    | dd :: dctx =>
      (* the tail is outer: its entries come first *)
      obind (ih_entries_from (S m) dctx q) (fun outer =>
      let decl := match nth_error brctx m with Some d => d | None => dd end in
      obind (ih_entries_at m (q + #|outer|) dd decl) (fun here => Some (outer ++ here)))
    end.

  Definition ih_entries : option (list ih_entry) := ih_entries_from 0 dctx 0.

  (** The context of the induction hypotheses, innermost first. *)
  Definition ih_context (ihs : list ih_entry) : context :=
    List.rev (map (fun e => ih_decl (match nth_error brctx e.(ih_pos) with
                                     | Some d => d.(decl_name)
                                     | None => {| binder_name := nAnon; binder_relevance := Relevant |}
                                     end) e) ihs).

  (** The [q]-th induction hypothesis of [l] for position [m] and
      definition [k'], applied to [bargs] and [rest]; [nih] hypotheses in all,
      at depth [k].  The call it replaces is [f_k' Δ_fixed idx (y bargs) rest],
      [spine] the annotations of its arguments up to [y bargs]. *)
  Fixpoint find_ih (k nih m k' : nat) (spine : list app_annot) (idx : list term)
      (bargs : list app_annot) (rest : list app_annot) (l : list ih_entry) (q : nat) :
      option term :=
    match l with
    | [] => None
    | e :: l =>
      if (e.(ih_pos) =? m) && (e.(ih_def) =? k') then
        let L := k + nih - q in
        if (#|bargs| =? #|e.(ih_tele)|) &&
           (* the call is at the indices of the type of [y bargs] *)
           (idx == map (fun t => subst (List.rev (map aa_arg bargs)) 0
                                   (lift L #|e.(ih_tele)| t)) e.(ih_idx)) &&
           (* its applications are propositional when the types say so *)
           forallb (fun a => Sort.is_propositional a.(aa_scod) ==
                             Sort.is_propositional e.(ih_sort)) spine &&
           forallb (fun a => Sort.is_propositional a.(aa_scod) ==
                             Sort.is_propositional e.(ih_ysort)) bargs then
          Some (mkApps (tRel (k + nih - 1 - q))
            (app_spine (lift_context L 0 e.(ih_tele)) e.(ih_sort)
               (lift L #|e.(ih_tele)| e.(ih_body)) (map aa_arg bargs) ++ rest))
        else None
      else find_ih k nih m k' spine idx bargs rest l (S q)
    end.

  (** The call handler of a branch: [f_k' Δ_fixed ī (y b̄) ā] becomes
      [ih b̄ ā].  The branch is under the [nrest] binders of [Δ_rest];
      [nidxs] are the numbers of indices of the definitions, [f_k'] takes
      [ī] at the [nth k' nidxs] positions of its indices. *)
  Definition branch_call (nfixed nrest nidx : nat) (nidxs : list nat) (ihs : list ih_entry)
      (k k' : nat) (stk : list app_annot) : option term :=
    let nih := #|ihs| in
    let nidx' := nth k' nidxs 0 in
    if #|stk| <=? nfixed + nidx' then None else
    let fixed_ok :=
      forallb (fun m => match nth_error stk m with
                        | Some a => a.(aa_arg) == tRel (k + nih + nB + nrest + nidx + nfixed - m)
                        | None => false end) (seq 0 nfixed) in
    if negb fixed_ok then None else
    match nth_error stk (nfixed + nidx') with
    | None => None
    | Some recarg =>
      match decompose_app recarg.(aa_arg) with
      | (tRel jj, bargs) =>
        if (k + nih <=? jj) && (jj <? k + nih + nB) then
          find_ih k nih (jj - k - nih) k' (firstn (nfixed + nidx' + 1) stk)
            (map aa_arg (firstn nidx' (skipn nfixed stk))) bargs
            (skipn (nfixed + nidx' + 1) stk) ihs 0
        else None
      | _ => None
      end
    end.
End IH.

(** ** The obligations of a block *)

Definition motive (predctx : context) (p : predicate term) : term :=
  it_mkLambda_or_LetIn predctx (tSort p.(psort)) (Sort.super p.(psort)) p.(preturn).

(** The return type [B'] of a definition, which lives under [Δ_fixed Δ_idx
    x Δ_rest], as the return type of a match on [x] under [Δ_rest]: the
    [S nidx] variables [idx x], [idx] the [nidx] innermost binders of
    [Δ_idx], are read off the predicate context instead. *)
Definition motive_return (nidx nrest : nat) (B' : term) : term :=
  let n := S nidx in
  subst (map tRel (seq n nrest) ++ map tRel (seq 0 n)) 0 (lift (nrest + n + n) (nrest + n) B').

Definition branch_obligation (kn : kername) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (nfix : nat) (shapes : list fix_def_shape)
    (sh : fix_def_shape) (p' : predicate term) (c : nat) (cdecl : constructor_body)
    (br : branch term) : option fix_obligation :=
  let ind := sh.(fs_ind) in
  let predctx := case_predicate_context ind mdecl idecl p' in
  let '(brctx, bty) := case_branch_type ind mdecl idecl p' br (motive predctx p') c cdecl in
  let nB := #|cdecl.(cstr_args)| in
  if #|br.(bcontext)| =? #|cdecl.(cstr_args)| then
    (* the induction hypotheses are read at the depth of [Δ_rest], whose
       binders sit between the indices and the branch *)
    obind (ih_entries kn sh.(fs_nup) shapes (sh.(fs_nidx) + #|sh.(fs_rest)|) nB
             cdecl.(cstr_args) brctx) (fun ihs =>
    let nih := #|ihs| in
    obind (abstract (nB + (#|sh.(fs_rest)| + #|sh.(fs_tele)|)) nfix nih
             (branch_call nB sh.(fs_nfixed) #|sh.(fs_rest)| sh.(fs_nidx) (map fs_nidx shapes) ihs)
             0 [] br.(bbody)) (fun t =>
    Some {| ob_ctx := ih_context brctx ihs ++ brctx ++ sh.(fs_rest) ++ sh.(fs_tele);
            ob_term := t; ob_type := lift0 nih bty; ob_sort := p'.(psort) |}))
  else None.

Definition def_obligations (kn : kername) (mdecl : mutual_inductive_body)
    (nfix : nat) (shapes : list fix_def_shape) (sh : fix_def_shape) : option (list fix_obligation) :=
  obind (nth_error mdecl.(ind_bodies) sh.(fs_ind).(inductive_ind)) (fun idecl =>
  if match idecl.(ind_kelim) with Some _ => true | None => false end &&
     wf_predicateb mdecl idecl sh.(fs_p) && wf_branchesb idecl sh.(fs_brs) then
    let p := sh.(fs_p) in
    obind (map_option_out (map (abstract (#|sh.(fs_rest)| + #|sh.(fs_tele)|) nfix 0 no_call 0 [])
             p.(pparams))) (fun pars' =>
    obind (map_option_out (map (abstract (#|sh.(fs_rest)| + #|sh.(fs_tele)|) nfix 0 no_call 0 [])
             p.(pindices))) (fun inds' =>
    (* the match is at the parameters and universe instance of the type of
       x, and its return type is propositional when [B'] is *)
    if (pars' == sh.(fs_pars)) && (p.(puinst) == sh.(fs_u)) &&
       (#|p.(pcontext)| =? S sh.(fs_nidxT)) &&
       (Sort.is_propositional p.(psort) == Sort.is_propositional sh.(fs_score)) then
      (* the obligations are at the motive [fun idx x => B'] of the
         definition, [idx] the indices among [Δ_idx], not at the return
         type of the match *)
      let p' := {| pparams := pars'; pindices := inds'; psort := sh.(fs_score);
                   puinst := p.(puinst); pcontext := p.(pcontext);
                   preturn := motive_return sh.(fs_nidxT) #|sh.(fs_rest)| sh.(fs_core) |} in
      map_option_out (mapi (fun c '(cdecl, br) =>
        branch_obligation kn mdecl idecl nfix shapes sh p' c cdecl br)
        (combine idecl.(ind_ctors) sh.(fs_brs)))
    else None))
  else None).

(** The definitions of a block recurse on the inductive at the same
    parameters and universe instance, and their return types are all
    propositional or all not: an induction hypothesis for one definition is
    used at the recursive arguments of another, and a solution of the block
    is built for a propositional motive or for an informative one. *)
Definition uniform_block (sh : fix_def_shape) (rest : list fix_def_shape) : bool :=
  forallb (fun sh' => (Sort.is_propositional sh'.(fs_score) == Sort.is_propositional sh.(fs_score)) &&
                      (sh'.(fs_u) == sh.(fs_u)) && (sh'.(fs_fpars) == sh.(fs_fpars))) rest.

(** [None] when the block is not recursor-shaped. *)
Definition fix_obligations_lk (lk : kername -> option mutual_inductive_body) (mfix : mfixpoint) :
    option (list fix_obligation) :=
  obind (map_option_out (map (def_shape_lk lk) mfix)) (fun shapes =>
  match shapes with
  | [] => None
  | sh :: rest =>
    let kn := sh.(fs_ind).(inductive_mind) in
    if forallb (fun sh' => (sh'.(fs_ind).(inductive_mind) == kn) &&
                           (sh'.(fs_fixed) == sh.(fs_fixed))) rest then
      if uniform_block sh rest then
        match lk kn with
        | Some mdecl =>
          (* the recursive arguments are at the uniform parameters
             ([uniform_prefix_ok]) *)
          if recargs_prefix_ok sh.(fs_nup) kn mdecl then
            obind (map_option_out (map (def_obligations kn mdecl #|mfix| shapes) shapes))
              (fun obs => Some (concat obs))
          else None
        | None => None
        end
      else None
    else None
  end).

Definition fix_obligations (Σ : global_env) : mfixpoint -> option (list fix_obligation) :=
  fix_obligations_lk (lookup_ind Σ).

(** An obligation no derivation satisfies: its closed form is the
    existential variable [tEvar 0 []], which no typing rule types. *)
Definition annotation_mismatch : fix_obligation :=
  {| ob_ctx := []; ob_term := tEvar 0 []; ob_type := tSort Sort.type0; ob_sort := Sort.type1 |}.

(** The obligations the typing rule asks for.  A block whose skeleton the
    guard accepts but whose annotations fail the check has the obligation
    [annotation_mismatch], so that [type_Fix] rejects it. *)
Definition fix_obligation_list (Σ : global_env) (mfix : mfixpoint) : list fix_obligation :=
  match fix_obligations Σ mfix with Some l => l | None => [annotation_mismatch] end.

(** ** Acceptance

    The check on the nameless annotation skeleton of the block, the
    inductive blocks being looked up through their nameless skeletons too:
    the guard reads neither annotations nor binder names, so it accepts
    alpha-equivalent blocks alike. *)
Definition guard_skeleton_def (d : def sort term) : def sort term :=
  map_def_anon nl nl (skeleton_def d).

Definition skeleton_lookup_ind (Σ : global_env) (kn : kername) : option mutual_inductive_body :=
  option_map nl_mutual_inductive_body (option_map guard_block_skeleton (lookup_ind Σ kn)).

Definition skeleton_accepted (Σ : global_env) (mfix : mfixpoint) : bool :=
  match fix_obligations_lk (skeleton_lookup_ind Σ) (map guard_skeleton_def mfix) with
  | Some _ => true
  | None => false
  end.

End FixShape.
