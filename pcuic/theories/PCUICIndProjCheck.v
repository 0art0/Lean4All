(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.PCUIC Require PCUICReflect PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.Common Require config BasicAst Universes.
From Equations.Prop Require DepElim.
From Stdlib Require ssreflect ssrbool.

(** * PCUICEqualityDec *)
(** Equality decisions for executable syntax checks.

    Derived equality decisions can inspect opaque component equality proofs
    when building their result for names, lists, or pairs. The reflected
    Boolean comparison exposes the decision's constructor without inspecting
    those proofs. *)
Import utils.
Import PCUICReflect.

Definition computable_eq_dec {A : Type} {r : ReflectEq A} (x y : A) :
    {x = y} + {x <> y} :=
  @Classes.eq_dec A (@ReflectEq_EqDec A r) x y.

(** * PCUICIndProjCheck *)
(** * The projections of an inductive block, decided

    [onProjections] is the last field of [on_ind_body] that is not about
    typing: a record's projections have to be as many as the constructor's
    fields, named after them, and each one's stored type has to be the
    field's type with the earlier fields replaced by projections.  Every one
    of those is an equality or a count, so the whole field is decidable and no
    elaboration is involved.

    The answer is a sum rather than a [sumbool] because [on_projections]
    carries an [Alli], which lives in [Type]. *)

Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import DepElim.
Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition sum_dec (A : Type) : Type := A + Box (A -> False).

Local Lemma reject_Alli_head {A} {P : nat -> A -> Type} {n x xs} :
  (P n x -> False) -> Alli P n (x :: xs) -> False.
Proof. intros reject all. depelim all. exact (reject p). Qed.

Local Lemma reject_Alli_tail {A} {P : nat -> A -> Type} {n x xs} :
  (Alli P (S n) xs -> False) -> Alli P n (x :: xs) -> False.
Proof. intros reject all. depelim all. exact (reject all). Qed.

Lemma Alli_sum_dec {A} (P : nat -> A -> Type)
    (pdec : forall n x, sum_dec (P n x)) (l : list A) :
  forall n, sum_dec (Alli P n l).
Proof.
  induction l as [|x l ih]; intro n.
  - left. constructor.
  - destruct (pdec n x) as [yes|[no]].
    + destruct (ih (S n)) as [yes'|[no']].
      * left. constructor; [exact yes|exact yes'].
      * right. apply box. exact (reject_Alli_tail no').
    + right. apply box. exact (reject_Alli_head no).
Defined.

Section Projections.
Context {cf : checker_flags}.

Definition on_proj_dec mdecl idecl mind i k p decl :
  { on_proj mdecl idecl mind i k p decl } +
  { ~ on_proj mdecl idecl mind i k p decl }.
Proof.
  destruct (computable_eq_dec (binder_name (decl_name decl))
    (nNamed p.(proj_name))) as [e1|n1];
    [|right; intros []; contradiction].
  destruct (computable_eq_dec p.(proj_type)
    (subst (projs {| inductive_mind := mind; inductive_ind := i |}
              mdecl.(ind_npars) (abstract_ind_instance mdecl)
              (to_extended_list_k (smash_context [] mdecl.(ind_params)) 1)
              (map proj_sort idecl.(ind_projs)) k)
       0 (lift 1 k (decl_type decl))))
    as [e2|n2]; [|right; intros []; contradiction].
  destruct (computable_eq_dec p.(proj_sort) decl.(decl_sort)) as [e3|n3];
    [|right; intros []; contradiction].
  destruct (computable_eq_dec p.(proj_relevance)
    decl.(decl_name).(binder_relevance)) as [e4|n4];
    [|right; intros []; contradiction].
  left. exact {| on_proj_name := e1; on_proj_type := e2;
                 on_proj_sort := e3; on_proj_relevance := e4 |}.
Defined.

Definition on_projection_dec mdecl idecl mind i cdecl k p :
  { on_projection mdecl idecl mind i cdecl k p } +
  { ~ on_projection mdecl idecl mind i cdecl k p }.
Proof.
  unfold on_projection.
  destruct (nth_error (smash_context [] (cdecl.(cstr_args) ++ mdecl.(ind_params)))
    (context_assumptions cdecl.(cstr_args) - S k)) as [decl|].
  - exact (on_proj_dec mdecl idecl mind i k p decl).
  - right. intros [].
Defined.

Definition on_projections_dec mdecl mind i idecl ind_indices cdecl :
  sum_dec (on_projections mdecl mind i idecl ind_indices cdecl).
Proof.
  destruct (computable_eq_dec #|idecl.(ind_ctors)| 1) as [e1|n1];
    [|right; apply box; intros []; contradiction].
  destruct (computable_eq_dec #|ind_indices| 0) as [e2|n2];
    [|right; apply box; intros []; contradiction].
  destruct (computable_eq_dec idecl.(ind_kelim) (Some IntoAny)) as [e3|n3];
    [|right; apply box; intros []; contradiction].
  destruct (computable_eq_dec mdecl.(ind_finite) BiFinite) as [e5|n5];
    [|right; apply box; intros []; contradiction].
  destruct (computable_eq_dec #|idecl.(ind_projs)|
    (context_assumptions cdecl.(cstr_args))) as [e4|n4];
    [|right; apply box; intros []; contradiction].
  destruct (Alli_sum_dec (fun n x => Box (on_projection mdecl idecl mind i cdecl n x))
    (fun n x =>
      match on_projection_dec mdecl idecl mind i cdecl n x with
      | left yes => inl (box yes)
      | right no => inr (box (fun h => no (unbox h)))
      end)
    idecl.(ind_projs) 0) as [yes|[no]].
  2: { right. apply box. intro h. apply no. exact (on_projs _ _ _ _ _ _ h). }
  left. exact {| on_projs_record := e1; on_projs_noidx := e2;
                 on_projs_elim := e3; on_projs_bifinite := e5; on_projs_all := e4; on_projs := yes |}.
Defined.

(** The field as [on_ind_body] states it: nothing to check when the block
    declares no projection, the record's conditions when it declares some and
    has exactly one constructor, and nothing to be done otherwise. *)
Definition on_projections_field_dec mdecl mind i idecl ind_indices :
  sum_dec (match idecl.(ind_projs), idecl.(ind_ctors) return Type with
           | [], _ => unit
           | _, [o] => on_projections mdecl mind i idecl ind_indices o
           | _, _ => Empty_set
           end).
Proof.
  destruct idecl.(ind_projs) as [|p ps]; [left; exact tt|].
  destruct idecl.(ind_ctors) as [|cd [|cd' cds]].
  - right. apply box. intros [].
  - exact (on_projections_dec mdecl mind i idecl ind_indices cd).
  - right. apply box. intros [].
Defined.

End Projections.
