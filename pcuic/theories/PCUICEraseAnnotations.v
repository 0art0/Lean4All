(* Distributed under the terms of the MIT license. *)
(** * The erasure of annotations

    [erase_annotations t] is the PCUIC image of what the translation to
    Template keeps of [t] (see [Conversion.PCUICErasureSimulation]).  It is
    defined here, on the syntax alone, so that the specification of typed
    conversion can read it (TO_REVIEW note 150.1). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICCases PCUICUnivSubst.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition er_sort : sort := sProp.
Definition er_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition er_ph : term := tSort er_sort.

Definition erase_context_with (f : term -> term) (Γ : context) : context :=
  map_context_su (fun _ => er_sort) f Γ.

Fixpoint erase_annotations (t : term) : term :=
  match t with
  | tRel n => tRel n
  | tVar n => tVar n
  | tEvar n args => tEvar n (map erase_annotations args)
  | tSort s => tSort s
  | tUp _ _ A => erase_annotations A
  | tUpA _ _ f => erase_annotations f
  | tProd na _ _ A B =>
      tProd na er_sort er_sort (erase_annotations A) (erase_annotations B)
  | tLambda na _ _ A _ b =>
      tLambda na er_sort er_sort (erase_annotations A) er_ph (erase_annotations b)
  | tLetIn na _ b A t _ =>
      tLetIn na er_sort (erase_annotations b) (erase_annotations A)
        (erase_annotations t) er_ph
  | tApp _ _ _ _ _ f a =>
      tApp er_name er_sort er_sort er_ph er_ph (erase_annotations f) (erase_annotations a)
  | tConst c u => tConst c u
  | tInd ind u args => tInd ind u (map erase_annotations args)
  | tConstruct ind k u args => tConstruct ind k u (map erase_annotations args)
  | tCase ci p c brs => tCase ci
      {| puinst := p.(puinst); psort := er_sort;
         pparams := map erase_annotations p.(pparams);
         pindices := map erase_annotations p.(pindices);
         pcontext := erase_context_with erase_annotations p.(pcontext);
         preturn := erase_annotations p.(preturn) |}
      (erase_annotations c)
      (map (fun b => {| bcontext := erase_context_with erase_annotations b.(bcontext);
                        bbody := erase_annotations b.(bbody) |}) brs)
  | tProj p _ _ _ c => tProj p Instance.empty [] er_sort (erase_annotations c)
  | tFix ds i =>
      tFix (map (map_def_su (fun _ => er_sort) erase_annotations erase_annotations) ds) i
  | tCoFix ds i =>
      tCoFix (map (map_def_su (fun _ => er_sort) erase_annotations erase_annotations) ds) i
  | tPrim p => tPrim (map_prim erase_annotations p)
  | tNat ind value => tNat ind value
  end.

Abbreviation ea := erase_annotations.
Definition erase_context (Γ : context) : context := erase_context_with ea Γ.
Definition erase_def : def sort term -> def sort term :=
  map_def_su (fun _ => er_sort) ea ea.

(** The core of a tower of lifts [tUp]: what the tower stands on. *)
Fixpoint up_core (T : term) : term :=
  match T with
  | tUp _ _ A => up_core A
  | _ => T
  end.

Lemma erase_lift t n k : ea (lift n k t) = lift n k (ea t).
Proof.
  induction t in n, k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    repeat progress (f_equal; solve_all).
Qed.

Lemma erase_subst t σ k : ea (subst σ k t) = subst (map ea σ) k (ea t).
Proof.
  induction t in k |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_k, map_branch_k,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  destruct (Nat.leb k n); cbn; [|reflexivity].
  rw nth_error_map. destruct (nth_error σ (n - k)); cbn; [now rw erase_lift|reflexivity].
Qed.

Lemma erase_subst_instance u t : ea (subst_instance u t) = subst_instance u (ea t).
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).

Qed.
