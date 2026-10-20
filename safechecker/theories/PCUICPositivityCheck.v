(* Distributed under the terms of the MIT license. *)
(** * Positivity of a constructor's type, checked

    [positive_cstr] and [positive_cstr_arg] of [Common.EnvironmentTyping] are
    the kernel's positivity relations, and the field [on_ctype_positive] of
    [on_constructor] asks for the first of them.  This file certifies them
    from syntax.  The boolean checker that used to sit beside them is
    commented out there and could not be revived: it read a recursive
    occurrence as a de Bruijn index into a context of arities, and in this
    syntax such an occurrence is a [tInd] node that NAMES the block.  So the
    checks here are the ones the relations spell out: the boolean occurrence
    test [no_block_occ], the block's own universe instance, and the number of
    arguments the occurrence carries.

    Nothing is typed: positivity is a syntactic condition, read after
    weak-head reduction.  An argument's type that still mentions the block
    and is neither a product nor a recursive occurrence is reduced one step
    ([head_reduct]) and read again, as Lean's [check_positivity]
    reads its [whnf].  The walk is bounded by fuel rather than structural,
    because a let in the telescope is zeta-reduced, as the relations do, and
    neither the substituted body nor a reduct is a subterm.  [None] is a failed check or exhausted fuel and is not a
    certificate of non-positivity, which is the convention the rest of the
    safechecker uses. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICEqualityDec TemplateAnnotationSearch PCUICPositivityReduce.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Positivity.
Context (Σ : global_env_ext) (kn : kername) (mdecl : mutual_inductive_body).

(** A recursive occurrence of the block in an ARGUMENT's type: the node names
    the block, carries the block's own instance, and is applied to as many
    arguments as the inductive has, none of which mentions the block. *)
Definition check_block_occurrence (Γ : context) (ind : inductive)
    (u : Instance.t) (l : list term) :
  option (∑ idecl, (#|l| = ind_realargs idecl) × All (no_block_occ kn Γ) l ×
    mdecl_at_i kn mdecl idecl ind × (u = abstract_ind_instance mdecl)).
Proof.
  destruct (computable_eq_dec u (abstract_ind_instance mdecl)) as [eu|_]; [|exact None].
  destruct (computable_eq_dec ind.(inductive_mind) kn) as [ekn|_]; [|exact None].
  refine (from_some (nth_error mdecl.(ind_bodies) ind.(inductive_ind))
    (fun idecl elook => _)).
  destruct (computable_eq_dec #|l| (ind_realargs idecl)) as [elen|_]; [|exact None].
  destruct (computable_eq_dec (forallb (no_block_occ kn Γ) l) true) as [eocc|_]; [|exact None].
  refine (Some (existT _ idecl (elen, (_, ((conj ekn elook), eu))))).
  apply forallb_All. exact eocc.
Defined.

(** An argument's type is positive when the block occurs in it only as the
    conclusion of its telescope. *)
Fixpoint check_positive_arg (fuel : nat) (Γ : context) (t : term) :
  option (positive_cstr_arg Σ kn mdecl Γ t).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  (* the cheap test first: the block does not occur at all *)
  destruct (computable_eq_dec (no_block_occ kn Γ t) true) as [eclosed|_];
    [exact (Some (pos_arg_closed Σ kn mdecl Γ t eclosed))|].
  (* any other head is read after one step of reduction *)
  pose (reduced := fun t0 =>
    match inspect (head_reduct Σ (S (PCUICSize.size t0)) Γ t0) with
    | exist (Some u) found =>
        option_map (pos_arg_red Σ kn mdecl Γ t0 u
          (pos_red_step Σ Γ t0 u u (head_reduct_sound Σ _ Γ t0 u found) (pos_red_refl Σ Γ u)))
          (check_positive_arg fuel Γ u)
    | exist None _ => None
    end).
  refine (match t as t0 return option (positive_cstr_arg Σ kn mdecl Γ t0) with
  | tInd ind u l => _
  | tLetIn na s b ty ty' T => _
  | tProd na sA sB ty ty' => _
  | t0 => reduced t0
  end).
  (* the goals come in the order of [term]'s constructors *)
  - destruct (computable_eq_dec (no_block_occ kn Γ ty) true) as [ety|_]; [|exact None].
    destruct (check_positive_arg fuel (vass na sA ty :: Γ) ty') as [h|];
      [|exact None].
    exact (Some (pos_arg_ass Σ kn mdecl Γ na sA sB ty ty' ety h)).
  - destruct (check_positive_arg fuel Γ (subst [b] 0 ty')) as [h|]; [|exact None].
    exact (Some (pos_arg_let Σ kn mdecl Γ na s b ty ty' T h)).
  - destruct (check_block_occurrence Γ ind u l)
      as [[idecl [elen [hall [hat eu]]]]|]; [|exact None].
    (* the rewrite stays INSIDE the [Some], so that the answer's head
       constructor is exposed without reducing an opaque equality *)
    refine (Some _). rw eu.
    exact (pos_arg_concl Σ kn mdecl Γ l ind idecl elen hall hat).
Defined.

(** And a constructor's type is positive when every argument of its telescope
    is and its conclusion is the block's own [i]-th inductive, applied to
    indices in which the block does not occur. *)
Fixpoint check_positive_cstr (fuel : nat) (i : nat) (Γ : context) (t : term) :
  option (positive_cstr Σ kn mdecl i Γ t).
Proof.
  destruct fuel as [|fuel]; [exact None|].
  refine (match t as t0 return option (positive_cstr Σ kn mdecl i Γ t0) with
  | tInd ind u l => _
  | tLetIn na s b ty ty' T => _
  | tProd na sA sB ty ty' => _
  | _ => None
  end).
  - destruct (check_positive_arg fuel Γ ty) as [harg|]; [|exact None].
    destruct (check_positive_cstr fuel i (vass na sA ty :: Γ) ty') as [h|];
      [|exact None].
    exact (Some (pos_ass Σ kn mdecl i Γ na sA sB ty ty' harg h)).
  - destruct (check_positive_cstr fuel i Γ (subst [b] 0 ty')) as [h|];
      [|exact None].
    exact (Some (pos_let Σ kn mdecl i Γ na s b ty ty' T h)).
  - destruct (computable_eq_dec ind (mkInd kn i)) as [eind|_]; [|exact None].
    destruct (computable_eq_dec u (abstract_ind_instance mdecl)) as [eu|_]; [|exact None].
    destruct (computable_eq_dec (forallb (no_block_occ kn Γ) l) true) as [eocc|_]; [|exact None].
    refine (Some _). rw eind eu.
    refine (pos_concl Σ kn mdecl i Γ l _).
    apply forallb_All. exact eocc.
Defined.

(** The field [on_ctype_positive] of [on_constructor], read off a declared
    constructor. *)
Definition check_constructor_positive (fuel : nat) (i : nat)
    (cdecl : constructor_body) :
  option (positive_cstr Σ kn mdecl i [] cdecl.(cstr_type)) :=
  check_positive_cstr fuel i [] cdecl.(cstr_type).

End Positivity.
