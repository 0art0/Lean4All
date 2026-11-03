(* Distributed under the terms of the MIT license. *)
(** Syntax shared by the computational relation of [PCUICDeepNormal] and the
    certified one of [PCUICNormalCertificate]: the types a case node is
    compared at, their common judgment index, and the head shapes the two
    determinism analyses rule out.
    Nothing here mentions either relation. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICUnivSubst
  PCUICCases PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Export PCUICNormalForms.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

(** The motive and branch type are computed from the annotations of the
    predicate and from the declared inductive telescope. *)
Definition case_predicate_term ci mdecl idecl (p : predicate term) :=
  case_motive (case_predicate_context ci.(ci_ind) mdecl idecl p) p.

Definition case_result_type ci mdecl idecl p indices c :=
  case_type (case_predicate_context ci.(ci_ind) mdecl idecl p) p indices c.

Definition case_branch_result ci mdecl idecl p br cdecl :=
  case_branch_type ci.(ci_ind) mdecl idecl p br
    (case_predicate_term ci mdecl idecl p) 0 cdecl.

Definition case_comparison_left ci mdecl idecl p br cdecl indices c :=
  lift0 #|(case_branch_result ci mdecl idecl p br cdecl).1|
    (case_result_type ci mdecl idecl p indices c).

Definition isFixApp (t : term) : bool :=
  match head t with tFix _ _ => true | _ => false end.

(** * Values do not step

    Every case of the determinism analysis needs to know that a contraction
    rule and a congruence rule cannot both apply, and each time the reason is
    the same: the congruence asks a subterm to step, and the subterm the
    contraction matched on is a value. *)
Definition value_former (t : term) : bool :=
  match t with
  | tLambda _ _ _ _ _ _ | tConstruct _ _ _ _ | tSort _
  | tProd _ _ _ _ _ | tInd _ _ _ | tCoFix _ _ | tPrim _ => true
  | _ => false
  end.

(** A constructor application is a value: in this syntax a constructor is fully
    applied, so [isConstruct_app] tests the node itself. *)
Lemma isConstruct_app_value_former t :
  isConstruct_app t = true -> value_former t = true.
Proof. destruct t; try discriminate; reflexivity. Qed.

Lemma value_former_head t : value_former t = true -> head t = t.
Proof. destruct t; try discriminate; reflexivity. Qed.

(** A fixed point applied to a spine is never one, whatever the spine: its
    head is the block, and a value former is its own head. *)
Lemma value_former_mkApps_fix mfix idx args :
  value_former (mkApps (tFix mfix idx) args) = false.
Proof.
  destruct (value_former (mkApps (tFix mfix idx) args)) eqn:e;
    [exfalso|reflexivity].
  pose proof (value_former_head _ e) as eh.
  rw head_mkApps in eh. cbn in eh.
  rw -eh in e. discriminate e.
Qed.

Definition head_cofix (t : term) : bool :=
  match head t with tCoFix _ _ => true | _ => false end.

(** * Lean's quotient reductions

    A quotient constant is known by the kind its declaration records, never by
    its name.  The side conditions below are booleans over the environment so
    that the computational relation can mention them; the rules themselves
    speak of [declared_constant], and well-formedness identifies the two. *)
Definition quot_kind_of (Σ : global_env) (t : term) : option quot_kind :=
  match t with
  | tConst c _ =>
      match lookup_constant Σ c with Some d => d.(cst_quot) | None => None end
  | _ => None
  end.

(** The stuck value of the quotient reductions: [Quot.mk] with three nodes. *)
Definition quot_mk_spineb (Σ : global_env) (t : term) : bool :=
  let '(h, args) := decompose_app t in
  match quot_kind_of Σ h with Some QuotMk => #|args| =? 3 | _ => false end.

(** The annotations of a spine are principal for a type when each node
    stores the product the type has at that point of the walk: the walk
    starts at the head's declared type and continues at the codomain
    instantiated by the node's argument.  The binder name is the type's, so
    the node's own name is not compared. *)
Fixpoint principal_annotsb (ty : term) (args : list app_annot) : bool :=
  match args with
  | [] => true
  | n :: args =>
      match ty with
      | tProd na sA sB A B =>
          eqb ty (tProd na n.(aa_sdom) n.(aa_scod) n.(aa_dom) n.(aa_cod)) &&
          principal_annotsb (subst10 n.(aa_arg) B) args
      | _ => false
      end
  end.

(** A [Quot.mk] spine whose annotations are the declared type's, at the
    head's own instance: the only shape [Quot.ind] reduces on. *)
Definition quot_mk_principal_spineb (Σ : global_env) (t : term) : bool :=
  let '(h, args) := decompose_app t in
  match h with
  | tConst c u =>
      match lookup_constant Σ c with
      | Some d =>
          match d.(cst_quot) with
          | Some QuotMk => (#|args| =? 3) && principal_annotsb d.(cst_type)@[u] args
          | _ => false
          end
      | None => false
      end
  | _ => false
  end.

(** An eliminator waiting for the node the reductions match on: [Quot.lift]
    with five nodes or [Quot.ind] with four.  Applying it to one more node is
    the business of the quotient rules alone, so the application congruence
    for neutrals stops here. *)
Definition quot_eliminator_headb (Σ : global_env) (f : term) : bool :=
  let '(h, args) := decompose_app f in
  match quot_kind_of Σ h with
  | Some QuotLift => #|args| =? 5
  | Some QuotInd => #|args| =? 4
  | _ => false
  end.

Lemma quot_eliminator_headb_const (Σ : global_env) c u :
  quot_eliminator_headb Σ (tConst c u) = false.
Proof.
  unfold quot_eliminator_headb, quot_kind_of. cbn.
  destruct (lookup_constant Σ c) as [d|]; cbn; [destruct (cst_quot d) as [k|]; [destruct k|]|]; reflexivity.
Qed.

(** The reduct applies the eliminator's function [f] to the element [a] of the
    [Quot.mk] node.  The node of that application is read off the schema: the
    domain of the function binder of the constant's type, which is the fourth
    binder of both schemas, instantiated by the three leading nodes.  It is a
    product syntactically, and the premise of the rule names its parts. *)
Definition quot_function_domain (ty : term) (u : Instance.t) (n1 n2 n3 : app_annot) :
    option term :=
  match ty@[u] with
  | tProd _ _ _ _ (tProd _ _ _ _ (tProd _ _ _ _ (tProd _ _ _ D _))) =>
      Some (subst0 [n3.(aa_arg); n2.(aa_arg); n1.(aa_arg)] D)
  | _ => None
  end.

(** A node whose head is a fixpoint or a cofixpoint block is not one of the
    nodes the other rules match on, and with a nonempty spine that cannot be
    read off the node's own constructor, so the two HEADS are compared. *)
Ltac head_absurd :=
  match goal with
  | H : _ = mkApps (tFix _ _) _ |- _ => apply (f_equal head) in H
  | H : mkApps (tFix _ _) _ = _ |- _ => apply (f_equal head) in H
  | H : _ = mkApps (tCoFix _ _) _ |- _ => apply (f_equal head) in H
  | H : mkApps (tCoFix _ _) _ = _ |- _ => apply (f_equal head) in H
  end;
  match goal with
  | H : head _ = head _ |- _ => rw ?head_mkApps in H; cbn in H; discriminate H
  end.

(** Two cofixpoint unfoldings of one scrutinee: align the spines, and the two
    [unfold_cofix] equations then agree. *)
Ltac cofix_spine_inj :=
  match goal with
  | H : mkApps (tCoFix _ _) _ = mkApps (tCoFix _ _) _ |- _ =>
      apply mkApps_notApp_inj in H as [he <-]; [| reflexivity | reflexivity];
      noconf he
  end.

From MetaRocq.Utils Require Import MRNoConfusion.

Module Export NormalizationJudgments.

(** All mutually recursive normalization judgments share one index, as in
    the normalization development for the unannotated syntax.  Application
    spines contain [app_annot] entries and fixpoint definitions contain their
    stored sorts. *)
Inductive normalization_judgment : Type :=
| nj_step (Γ : context) (t u : term)
| nj_red (Γ : context) (t u : term)
| nj_red_type (Γ : context) (A A' : term) (s : sort)
| nj_red_term (Γ : context) (t t' A : term) (s : sort)
| nj_whne (Γ : context) (t : term)
| nj_whnf (Γ : context) (t : term)
| nj_type (Γ : context) (A : term) (nA : normal_form) (s : sort)
| nj_type_whnf (Γ : context) (A : term) (nA : normal_form) (s : sort)
| nj_normal (Γ : context) (t : term) (n : normal_form)
    (A : term) (nA : normal_form) (s : sort)
| nj_normal_whnf (Γ : context) (t : term) (n : normal_form)
    (A : term) (nA : normal_form) (s : sort)
| nj_neutral (Γ : context) (t : term) (n : normal_form) (A : term) (s : sort)
(* The spine carries its head and inferred incoming type. Each step compares
   the normal form of that type with the product its annotation stores. *)
| nj_spine (Γ : context) (h : term) (T : term) (args : list app_annot)
    (n : normal_form) (T' : term)
| nj_args (Γ : context) (args : list term) (Δ : context) (n : normal_form)
(** The values of a primitive array, all at the type of form [nA]. *)
| nj_prims (Γ : context) (A : term) (nA : normal_form) (s : sort) (values : list term) (n : normal_form)
| nj_context (Γ Δ : context) (n : normal_form)
| nj_branches (Γ : context) (ci : case_info) (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) (p : predicate term) (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)) (n : normal_form)
| nj_mfix (Γ Ξ : context) (defs : mfixpoint) (n : normal_form).

Derive NoConfusion for normalization_judgment.

End NormalizationJudgments.
