(* Distributed under the terms of the MIT license. *)
(** * The erasure of annotations

    [erase_annotations t] is the PCUIC image of what the translation to
    Template keeps of [t] (see [Conversion.PCUICErasureSimulation]).  It is
    defined here, on the syntax alone, so that the specification of typed
    conversion can read it (TO_REVIEW note 150.1). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
  PCUICCases PCUICUnivSubst PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition er_sort : sort := sProp.
Definition er_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition er_ph : term := tSort er_sort.
Definition erase_context_with (f : term -> term) (Γ : context) : context :=
  map_context_su (fun _ => er_sort) f Γ.

(** ** String literals

    A string literal with names [n] and code points [p] stands for Lean's
    kernel expansion
    [String.ofList (List.cons Char (Char.ofNat c1) (... (List.nil Char)))].
    Its node carries an annotated PCUIC expansion: [string_shape] states that
    this expansion, read up to lifts and application annotations as an
    application spine, is the one of Lean. *)
Definition string_char_type (n : string_names) : term := tInd n.(sn_char) [] [].

(** The type of a string literal, [String]. *)
Definition string_type (n : string_names) : term := tInd n.(sn_string) [] [].

(** [spine_of t h args]: [t] is the head [h] applied to [args], through
    lifts and binary applications whatever their annotations; an inductive
    or a constructor is the head with no argument. *)
Inductive spine_of : term -> term -> list term -> Type :=
| spine_up s s' t h args : spine_of t h args -> spine_of (tUp s s' t) h args
| spine_upA A s' t h args : spine_of t h args -> spine_of (tUpA A s' t) h args
| spine_app na sA sB A B f a h args :
    spine_of f h args -> spine_of (tApp na sA sB A B f a) h (args ++ [a])
| spine_const c u : spine_of (tConst c u) (tConst c u) []
| spine_ind i u args : spine_of (tInd i u args) (tInd i u []) args
| spine_construct i k u args : spine_of (tConstruct i k u args) (tConstruct i k u []) args
| spine_nat i v : spine_of (tNat i v) (tNat i v) [].

Fixpoint string_list_shape (n : string_names) (p : string_payload) (l : term) : Type :=
  match p with
  | [] => ∑ ch, spine_of l (tConstruct n.(sn_list) 0 n.(sn_list_univ) []) [ch] ×
      spine_of ch (string_char_type n) []
  | c :: p => ∑ ch x v rest,
      spine_of l (tConstruct n.(sn_list) 1 n.(sn_list_univ) []) [ch; x; rest] ×
      spine_of ch (string_char_type n) [] ×
      spine_of x (tConst n.(sn_of_nat) []) [v] ×
      spine_of v (tNat (mkInd n.(sn_nat) 0) c) [] ×
      string_list_shape n p rest
  end.

Definition string_shape (n : string_names) (p : string_payload) (e : term) : Type :=
  ∑ l, spine_of e (tConst n.(sn_of_list) []) [l] × string_list_shape n p l.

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
  | tStr n p e => tStr n p (erase_annotations e)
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

Lemma erase_subst_instance u t : ea t@[u] = (ea t)@[u].
Proof.
  induction t using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate, map_branch,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
Qed.

Lemma erase_rename f t : ea (rename f t) = rename f (ea t).
Proof.
  induction t in f |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift, map_branch_shift,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
Qed.

Lemma erase_up k σ : forall i, ea (up k σ i) = up k (fun j => ea (σ j)) i.
Proof.
  intros i; unfold up. destruct (k <=? i); cbn; [now rw erase_rename|reflexivity].
Qed.

Lemma erase_inst σ t : ea (inst σ t) = inst (fun i => ea (σ i)) (ea t).
Proof.
  induction t in σ |- * using term_forall_list_ind; cbn in *;
    autorewrite with map; unfold map_def, map_def_su, map_predicate_shift, map_branch_shift,
    erase_context_with, map_context_su, map_decl_su in *;
    cbn in *; autorewrite with map; cbn; solve_all; try easy;
    try (repeat progress (f_equal; solve_all; try (rw ?IHt1 ?IHt2 ?IHt3 ?IHt4; apply inst_ext; intros ?; apply erase_up))).
  all: match goal with H : forall σ, ea (inst σ ?t) = _ |- ea (inst (up ?k ?s) ?t) = _ =>
         rw H; apply inst_ext; intros ?; apply erase_up end.
Qed.
