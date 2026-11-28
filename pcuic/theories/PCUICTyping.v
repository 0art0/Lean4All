(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Primitive NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICPrimitive
  PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICUtils PCUICPosition PCUICNatLiteralShape.
From MetaRocq.PCUIC Require Export PCUICCumulativitySpec PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations.
From MetaRocq.PCUIC Require Export PCUICCases.

Import MRMonadNotation.

(* TODO: remove this export *)
From MetaRocq.Utils Require Export LibHypsNaming.

From Stdlib Require Import ssreflect ssrbool.
From Equations.Type Require Import Relation.
From Equations Require Import Equations.
Set Equations With UIP.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(** * Typing derivations

  Inductive relations for reduction, conversion and typing of PCUIC terms.
  These come with many additional functions, to define the reduction operations,
  deal with arities, declarations in the environment etc...

 *)

Fixpoint isArity T :=
  match T with
  | tSort u => true
  (* A let used as a TYPE has the type expression as its body, the fifth field;
     the sixth is that body's own type, which an annotated [tLetIn] records. *)
  | tProd _ _ _ _ codom => isArity codom
  | tLetIn _ _ _ _ body _ => isArity body
  | _ => false
  end.

(* [type_of_constructor] is defined in PCUICAst.v, which is upstream of
   PCUICCumulativitySpec.v where [conv_Construct] needs it. *)

(** ** Typing relation *)

Include PCUICEnvTyping.

(** A declaration with constructors admits elimination into its own sort. *)
Lemma check_ind_elimination Σ kelim ctors cdecls finite s :
  cdecls <> [] -> check_ind_sorts Σ kelim ctors cdecls finite s ->
  is_allowed_ind_elimination kelim s = true.
Proof.
  intros nonempty [[permissions] bounds].
  destruct permissions as [allowed|[_ empty]]; [exact allowed|contradiction].
Qed.

Lemma check_prop_elimination Σ kelim ctors cdecls finite :
  cdecls <> [] -> check_ind_sorts Σ kelim ctors cdecls finite sProp ->
  is_allowed_ind_elimination kelim sProp = true.
Proof. exact (check_ind_elimination Σ kelim ctors cdecls finite sProp). Qed.

Lemma check_completed_ind_elimination Σ kelim ctors cdecls finite s :
  check_ind_sorts Σ (Some kelim) ctors cdecls finite s ->
  is_allowed_elimination kelim s = true.
Proof.
  intros [[[allowed|[unfinished _]]] _];
    [exact allowed|discriminate unfinished].
Qed.


Reserved Notation "'wf_local' Σ Γ " (at level 9, Σ, Γ at next level).

(* [Σ ⨾ Γ ⊢ t : T] is the notation that is printed; the ASCII form
   [Σ ;;; Γ |- t : T] is still parsed. *)
Reserved Notation " Σ ⨾ Γ ⊢ t : T " (at level 50, Γ, t, T at next level).
Reserved Notation " Σ ;;; Γ |- t : T " (at level 50, Γ, t, T at next level).




(** ** The local contexts of the typing rules

    [All_local_env_c P Γ] is [All_local_env (lift_typing1 P) Γ] with the
    judgement of each declaration written out: the fields of
    [localenv_c_abs] and [localenv_c_def] are the components of
    [lift_typing0 (P Γ) (j_vass_s na t s)] and of
    [lift_typing0 (P Γ) (Judge (Some b) t (Some s) (Some na.(binder_relevance)))],
    with the same [Box], the [Box] first, then the judgements in their order,
    then the rest of the context last.  The typing relation is thus a
    direct parameter of the container, and not an argument of the defined
    function [lift_typing0], which is how the rules of [typing] below refer to
    the local context.  Everywhere else [wf_local] stays the generic
    [All_local_env] over judgements; [All_local_env_of_c] and
    [All_local_env_c_of] convert between the two. *)
Inductive All_local_env_c (P : context -> term -> term -> Type) : context -> Type :=
| localenv_c_nil :
    All_local_env_c P []
| localenv_c_abs Γ na s t s' :
    Box (s = s' /\ isSortRel s' na.(binder_relevance)) ->
    P Γ t (tSort s') ->
    All_local_env_c P Γ ->
    All_local_env_c P (Γ ,, vass na s t)
| localenv_c_def Γ na s b t s' :
    Box (s = s' /\ isSortRel s' na.(binder_relevance)) ->
    P Γ b t ->
    P Γ t (tSort s') ->
    All_local_env_c P Γ ->
    All_local_env_c P (Γ ,, vdef na s b t).
Arguments localenv_c_nil {P}.
Arguments localenv_c_abs {P Γ na s t s'} _ _ _.
Arguments localenv_c_def {P Γ na s b t s'} _ _ _ _.
Derive Signature for All_local_env_c.

Fixpoint All_local_env_of_c {P Γ} (w : All_local_env_c P Γ)
  : All_local_env (lift_typing1 P) Γ :=
  match w with
  | localenv_c_nil => localenv_nil
  | @localenv_c_abs _ Γ na s t s' e p w =>
      localenv_cons_abs (typing := lift_typing1 P) (All_local_env_of_c w)
        (tt, (s'; (p, e)))
  | @localenv_c_def _ Γ na s b t s' e pb pt w =>
      localenv_cons_def (typing := lift_typing1 P) (All_local_env_of_c w)
        (pb, (s'; (pt, e)))
  end.

Fixpoint All_local_env_c_of {P Γ} (w : All_local_env (lift_typing1 P) Γ)
  : All_local_env_c P Γ :=
  match w with
  | localenv_nil => localenv_c_nil
  | @localenv_cons_abs _ Γ na s t w p =>
      localenv_c_abs p.2.π2.2 p.2.π2.1 (All_local_env_c_of w)
  | @localenv_cons_def _ Γ na s b t w p =>
      localenv_c_def p.2.π2.2 p.1 p.2.π2.1 (All_local_env_c_of w)
  end.

Lemma All_local_env_c_of_of_c {P Γ} (w : All_local_env_c P Γ) :
  All_local_env_c_of (All_local_env_of_c w) = w.
Proof.
  induction w; cbn; congruence.
Qed.

Lemma All_local_env_of_c_c_of {P Γ} (w : All_local_env (lift_typing1 P) Γ) :
  All_local_env_of_c (All_local_env_c_of w) = w.
Proof.
  induction w as [|Γ na s t w IHw p|Γ na s b t w IHw p]; cbn; [reflexivity| |];
    rw IHw.
  - destruct p as [[] [s' [p e]]]. reflexivity.
  - destruct p as [pb [s' [p e]]]. reflexivity.
Qed.

(** The size of a curried local context, equal to [All_local_env_size] of its
    generic form ([All_local_env_size_of_c]).  It is a fixpoint of its own
    because [typing_size] below recurses through it. *)
Fixpoint All_local_env_c_size {P} (psize : forall Γ t T, P Γ t T -> size)
    Γ (w : All_local_env_c P Γ) : size :=
  match w with
  | localenv_c_nil => 0
  | @localenv_c_abs _ Γ na s t s' _ p w =>
      psize _ _ _ p + All_local_env_c_size psize _ w
  | @localenv_c_def _ Γ na s b t s' _ pb pt w =>
      psize _ _ _ pb + psize _ _ _ pt + All_local_env_c_size psize _ w
  end.

Lemma All_local_env_size_of_c {P} (psize : forall Γ t T, P Γ t T -> size)
    Γ (w : All_local_env_c P Γ) :
  All_local_env_size psize Γ (All_local_env_of_c w) = All_local_env_c_size psize Γ w.
Proof.
  induction w; cbn; congruence.
Qed.

Lemma All_local_env_c_size_c_of {P} (psize : forall Γ t T, P Γ t T -> size)
    Γ (w : All_local_env (lift_typing1 P) Γ) :
  All_local_env_c_size psize Γ (All_local_env_c_of w) = All_local_env_size psize Γ w.
Proof.
  pose proof (All_local_env_size_of_c psize Γ (All_local_env_c_of w)) as e.
  rw All_local_env_of_c_c_of in e. now symmetry.
Qed.

(** ** The fixpoint premises of the typing rules

    [All_def_type_c P Γ mfix] is [All (on_def_type (lift_typing1 P) Γ) mfix]
    and [All_def_body_c P types Γ mfix] is
    [All (on_def_body (lift_typing1 P) types Γ) mfix], with the judgement of
    each definition written out: the fields of [All_def_type_c_cons] and
    [All_def_body_c_cons] are the components of
    [lift_typing0 (P Γ) (TypUnivRel d.(dtype) d.(dsort) d.(dname).(binder_relevance))]
    and of
    [lift_typing0 (P (Γ ,,, types)) (TermTypRel d.(dbody) (lift0 #|types| d.(dtype)) d.(dname).(binder_relevance))],
    with the same [Box] (the [unit] of a judgement without a term is
    dropped), the [Box] first, then the judgements in their order, then the
    remaining definitions last.  As for [All_local_env_c], the typing relation
    is thus a direct parameter of the container; everywhere outside the rules
    of [typing] the generic [All] over [on_def_type] / [on_def_body] stays,
    and [All_def_type_of_c], [All_def_type_c_of], [All_def_body_of_c],
    [All_def_body_c_of] convert between the two. *)
Inductive All_def_type_c (P : context -> term -> term -> Type) (Γ : context)
  : mfixpoint -> Type :=
| All_def_type_c_nil :
    All_def_type_c P Γ []
| All_def_type_c_cons d s mfix :
    Box (d.(dsort) = s /\ isSortRel s d.(dname).(binder_relevance)) ->
    P Γ d.(dtype) (tSort s) ->
    All_def_type_c P Γ mfix ->
    All_def_type_c P Γ (d :: mfix).
Arguments All_def_type_c_nil {P Γ}.
Arguments All_def_type_c_cons {P Γ d s mfix} _ _ _.
Derive Signature for All_def_type_c.

Inductive All_def_body_c (P : context -> term -> term -> Type) (types Γ : context)
  : mfixpoint -> Type :=
| All_def_body_c_nil :
    All_def_body_c P types Γ []
| All_def_body_c_cons d s mfix :
    Box (True /\ isSortRel s d.(dname).(binder_relevance)) ->
    P (Γ ,,, types) d.(dbody) (lift0 #|types| d.(dtype)) ->
    P (Γ ,,, types) (lift0 #|types| d.(dtype)) (tSort s) ->
    All_def_body_c P types Γ mfix ->
    All_def_body_c P types Γ (d :: mfix).
Arguments All_def_body_c_nil {P types Γ}.
Arguments All_def_body_c_cons {P types Γ d s mfix} _ _ _ _.
Derive Signature for All_def_body_c.

Fixpoint All_def_type_of_c {P Γ mfix} (w : All_def_type_c P Γ mfix)
  : All (on_def_type (lift_typing1 P) Γ) mfix :=
  match w with
  | All_def_type_c_nil => All_nil
  | @All_def_type_c_cons _ _ d s mfix e p w =>
      @All_cons _ (on_def_type (lift_typing1 P) Γ) d mfix (tt, (s; (p, e)))
        (All_def_type_of_c w)
  end.

Fixpoint All_def_type_c_of {P Γ mfix} (w : All (on_def_type (lift_typing1 P) Γ) mfix)
  : All_def_type_c P Γ mfix :=
  match w with
  | All_nil => All_def_type_c_nil
  | @All_cons _ _ _ _ p w =>
      All_def_type_c_cons p.2.π2.2 p.2.π2.1 (All_def_type_c_of w)
  end.

Fixpoint All_def_body_of_c {P types Γ mfix} (w : All_def_body_c P types Γ mfix)
  : All (on_def_body (lift_typing1 P) types Γ) mfix :=
  match w with
  | All_def_body_c_nil => All_nil
  | @All_def_body_c_cons _ _ _ d s mfix e pb pt w =>
      @All_cons _ (on_def_body (lift_typing1 P) types Γ) d mfix (pb, (s; (pt, e)))
        (All_def_body_of_c w)
  end.

Fixpoint All_def_body_c_of {P types Γ mfix}
    (w : All (on_def_body (lift_typing1 P) types Γ) mfix)
  : All_def_body_c P types Γ mfix :=
  match w with
  | All_nil => All_def_body_c_nil
  | @All_cons _ _ _ _ p w =>
      All_def_body_c_cons p.2.π2.2 p.1 p.2.π2.1 (All_def_body_c_of w)
  end.

Lemma All_def_type_c_of_of_c {P Γ mfix} (w : All_def_type_c P Γ mfix) :
  All_def_type_c_of (All_def_type_of_c w) = w.
Proof.
  induction w; cbn; congruence.
Qed.

Lemma All_def_type_of_c_c_of {P Γ mfix} (w : All (on_def_type (lift_typing1 P) Γ) mfix) :
  All_def_type_of_c (All_def_type_c_of w) = w.
Proof.
  induction w as [|d mfix p w IHw]; cbn; [reflexivity|]. rw IHw.
  destruct p as [[] [s [p e]]]. reflexivity.
Qed.

Lemma All_def_body_c_of_of_c {P types Γ mfix} (w : All_def_body_c P types Γ mfix) :
  All_def_body_c_of (All_def_body_of_c w) = w.
Proof.
  induction w; cbn; congruence.
Qed.

Lemma All_def_body_of_c_c_of {P types Γ mfix}
    (w : All (on_def_body (lift_typing1 P) types Γ) mfix) :
  All_def_body_of_c (All_def_body_c_of w) = w.
Proof.
  induction w as [|d mfix p w IHw]; cbn; [reflexivity|]. rw IHw.
  destruct p as [pb [s [p e]]]. reflexivity.
Qed.

(** The sizes of the curried fixpoint premises, equal to the [all_size] of
    [on_def_type_size] / [on_def_body_size] of their generic forms
    ([All_def_type_size_of_c], [All_def_body_size_of_c]).  They are fixpoints
    of their own because [typing_size] below recurses through them. *)
Fixpoint All_def_type_c_size {P} (psize : forall Γ t T, P Γ t T -> size)
    Γ mfix (w : All_def_type_c P Γ mfix) : size :=
  match w with
  | All_def_type_c_nil => 0
  | @All_def_type_c_cons _ _ d s mfix _ p w =>
      psize _ _ _ p + All_def_type_c_size psize _ _ w
  end.

Fixpoint All_def_body_c_size {P} (psize : forall Γ t T, P Γ t T -> size)
    types Γ mfix (w : All_def_body_c P types Γ mfix) : size :=
  match w with
  | All_def_body_c_nil => 0
  | @All_def_body_c_cons _ _ _ d s mfix _ pb pt w =>
      psize _ _ _ pb + psize _ _ _ pt + All_def_body_c_size psize _ _ _ w
  end.

Lemma All_def_type_size_of_c {P} (psize : forall Γ t T, P Γ t T -> size)
    Γ mfix (w : All_def_type_c P Γ mfix) :
  all_size (on_def_type (lift_typing1 P) Γ) (fun x p => on_def_type_size psize Γ x p) (All_def_type_of_c w)
  = All_def_type_c_size psize Γ mfix w.
Proof.
  induction w; cbn in *; [reflexivity|]; rw IHw; reflexivity.
Qed.

Lemma All_def_type_c_size_c_of {P} (psize : forall Γ t T, P Γ t T -> size)
    Γ mfix (w : All (on_def_type (lift_typing1 P) Γ) mfix) :
  All_def_type_c_size psize Γ mfix (All_def_type_c_of w)
  = all_size (on_def_type (lift_typing1 P) Γ) (fun x p => on_def_type_size psize Γ x p) w.
Proof.
  pose proof (All_def_type_size_of_c psize Γ mfix (All_def_type_c_of w)) as e.
  rw All_def_type_of_c_c_of in e. now symmetry.
Qed.

Lemma All_def_body_size_of_c {P} (psize : forall Γ t T, P Γ t T -> size)
    types Γ mfix (w : All_def_body_c P types Γ mfix) :
  all_size (on_def_body (lift_typing1 P) types Γ) (fun x p => on_def_body_size psize types Γ x p) (All_def_body_of_c w)
  = All_def_body_c_size psize types Γ mfix w.
Proof.
  induction w; cbn in *; [reflexivity|]; rw IHw; reflexivity.
Qed.

Lemma All_def_body_c_size_c_of {P} (psize : forall Γ t T, P Γ t T -> size)
    types Γ mfix (w : All (on_def_body (lift_typing1 P) types Γ) mfix) :
  All_def_body_c_size psize types Γ mfix (All_def_body_c_of w)
  = all_size (on_def_body (lift_typing1 P) types Γ) (fun x p => on_def_body_size psize types Γ x p) w.
Proof.
  pose proof (All_def_body_size_of_c psize types Γ mfix (All_def_body_c_of w)) as e.
  rw All_def_body_of_c_c_of in e. now symmetry.
Qed.

Scheme All for sigT.
Scheme All for All.
Scheme All for All_local_env.
Scheme All for All_local_env_c.
Scheme All for All_def_type_c.
Scheme All for All_def_body_c.

(** Inside the block below, [wf_local Σ Γ] is the curried
    [All_local_env_c (typing Σ) Γ].  That reading lives in a scope of its own,
    open for the block only; everywhere else [wf_local Σ Γ] is the generic
    [All_local_env] over judgements, declared right after the block. *)
Declare Scope typing_rules_scope.
#[local] Open Scope typing_rules_scope.

(** The names a string literal registers mention no universe variable and
    name declared inductive types: [String], [List], [Char] and [Nat] are
    declared in the environment, so a name fresh for the environment never
    occurs in a literal. *)
Definition registered_inductive (Σ : global_env) (ind : inductive) : bool :=
  match lookup_env Σ ind.(inductive_mind) with
  | Some (InductiveDecl m) =>
      match nth_error m.(ind_bodies) ind.(inductive_ind) with Some _ => true | None => false end
  | _ => false
  end.

Definition string_registered (Σ : global_env) (n : string_names) : bool :=
  closedu_string 0 n && forallb (registered_inductive Σ) (string_names_inductives n).

Inductive typing `{checker_flags} {gc : GuardChecker} : forall (Σ : global_env_ext) (Γ : context), term -> term -> Type :=
| type_Rel : forall Σ Γ n decl,
    wf_local Σ Γ ->
    nth_error Γ n = Some decl ->
    Σ ⨾ Γ ⊢ tRel n : lift0 (S n) decl.(decl_type)

| type_Sort : forall Σ Γ s,
    wf_local Σ Γ ->
    wf_sort Σ s ->
    Σ ⨾ Γ ⊢ tSort s : tSort (Sort.super s)

(* The annotation of a node carries every variable that its rule's premises
   and conclusion speak about, so inverting a derivation returns the node's
   own data rather than whatever the derivation happened to use. *)

| type_Prod : forall Σ Γ na A B s1 s2,
    lift_typing typing Σ Γ (j_vass_s na A s1) ->
    Σ ⨾ Γ ,, vass na s1 A ⊢ B : tSort s2 ->
    Σ ⨾ Γ ⊢ tProd na s1 s2 A B : tSort (Sort.sort_of_product s1 s2)

| type_Lambda : forall Σ Γ na A t B s1 s2,
    lift_typing typing Σ Γ (j_vass_s na A s1) ->
    Σ ⨾ Γ ,, vass na s1 A ⊢ B : tSort s2 ->
    Σ ⨾ Γ ,, vass na s1 A ⊢ t : B ->
    Σ ⨾ Γ ⊢ tLambda na s1 s2 A B t : tProd na s1 s2 A B

(* A let is typed by its zeta reduct.  The let-type [tLetIn na b B A] cannot
   be kept: it is itself a let node, so writing it down needs the sort of [A],
   which no field of the node carries.  Instantiating is also what Lean's
   kernel does for [letE].

   The body's type [A] is an ANNOTATION on the node, so it is sorted here, as
   [type_Lambda] sorts its codomain.  Substituting a let substitutes that
   annotation, so a congruence has to compare the two sides' copies of it, and
   [conv_LetIn] duly asks for [codom =s codom' : tSort s2].  Only a
   typing premise supplies the induction hypothesis that comparison needs;
   the typing boundary gives the sorting but not the comparison.  [sA] stays quantified
   rather than moving onto the node, as it does at [conv_zeta]. *)
| type_LetIn : forall Σ Γ na b B t A s sA,
    lift_typing typing Σ Γ (Judge (Some b) B (Some s) (Some na.(binder_relevance))) ->
    Σ ⨾ Γ ,, vdef na s b B ⊢ A : tSort sA ->
    Σ ⨾ Γ ,, vdef na s b B ⊢ t : A ->
    Σ ⨾ Γ ⊢ tLetIn na s b B t A : A{0 := b}

(* The paranoid premise [Σ ;;; Γ |- tProd na A B : tSort s] is replaced by the
   two premises it is built from.  They are more primitive, and they are what
   supplies [sA] and [sB] to the node.  The domain's premise is the BINDER's
   judgement, as in [type_Prod] and [type_Lambda] and as [conv_App] carries it:
   the codomain is typed in [Γ ,, vass na sA A], so anything that rebuilds that
   context (renaming, substitution, weakening) has to know that [sA] is the
   sort this binder records, and [wf_local] stores a declaration's sort
   existentially. *)
| type_App : forall Σ Γ t na A B sA sB u,
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
    Σ ⨾ Γ ⊢ t : tProd na sA sB A B ->
    Σ ⨾ Γ ⊢ u : A ->
    Σ ⨾ Γ ⊢ tApp na sA sB A B t u : B{0 := u}

| type_Const : forall Σ Γ cst u decl,
    wf_local Σ Γ ->
    declared_constant Σ cst decl ->
    consistent_instance_ext Σ decl.(cst_universes) u ->
    Σ ⨾ Γ ⊢ tConst cst u : decl.(cst_type)@[u]

(* An inductive type and a constructor are FULLY APPLIED, and these two rules
   are what REQUIRES it: the arguments have to fill the whole telescope the
   declaration gives.  Were a partly applied node typable, then
   [tApp na sA sB A B (tInd ind u args) a] and [tInd ind u (args ++ [a])] would
   be two terms for one type, and conversion would need a rule identifying
   them.  Full application is therefore what makes the representation unique,
   and it is why the arguments need no annotation of their own: the telescope,
   hence the type of the node, is a function of the node. *)

| type_Ind : forall Σ Γ ind u args mdecl idecl,
    wf_local Σ Γ ->
    declared_inductive Σ ind mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
    (* The type of a saturated node is never a product, so an inductive type's
       type is the SORT of the inductive and not its arity. *)
    Σ ⨾ Γ ⊢ tInd ind u args : tSort (idecl.(ind_sort)@[u])

| type_Construct : forall Σ Γ ind i u args mdecl idecl cdecl,
    wf_local Σ Γ ->
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind mdecl cdecl u)) ->
    (* The declared conclusion under the substitution the arguments make; that
       substitution is a function of them, which is what unicity of typing
       needs.  [type_of_constructor], the declared type of the constructor as a
       function, is no longer the type of any term. *)
    Σ ⨾ Γ ⊢ tConstruct ind i u args : cstr_node_type ind mdecl cdecl u args

| type_Case : forall Σ Γ ci p c brs indices ps mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := case_motive predctx p in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps ->
    (* The scrutinee's type is the fully applied NODE, whose arguments are the
       parameters and the indices the match stores.  That its own typing is an
       instance of [type_Ind] is exactly what [ind_inst] of
       [case_side_conditions] provides. *)
    Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                         mdecl idecl indices predctx  ->
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
                        mdecl idecl ptm brs ->
    (* Expose the sorting of the computed result to induction principles. *)
    Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
    Σ ⨾ Γ ⊢ tCase ci p c brs : case_type predctx p indices c

(* [u], [args] and [s] are all read off the node, so nothing this rule speaks
   about is existentially quantified.  [args] is a list of PLAIN terms: it is
   the arguments of the fully applied [tInd] node the scrutinee's type is. *)
| type_Proj : forall Σ Γ p c u mdecl idecl cdecl pdecl args s,
    declared_projection Σ p mdecl idecl cdecl pdecl ->
    (* The node records the instance, so this rule speaks about it, and it asks
       for it to be declared as [type_Ind], [type_Construct] and [type_Const]
       each do for the instance THEY record.  The typing boundary recovers this from the
       scrutinee's typing ([annotated_scrutinee_instance]), so the premise is
       redundant; it is carried because the files that build a projection
       congruence by induction on THIS rule, [PCUICSubstCongr.v] among them,
       are below the typing boundary and [conv_Proj] compares the two instances. *)
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    Σ ⨾ Γ ⊢ c : tInd p.(proj_ind) u args ->
    #|args| = ind_npars mdecl ->
    (* The parameters are ON the node, so they are duplicated data and they get
       a walk of their own, along the inductive's declared parameters at the
       instance the node records, exactly as [type_Ind] and [type_Construct]
       walk the arguments they carry.  [conv_Proj] compares the two sides'
       copies of this list, and only a walk here supplies the induction
       hypothesis that comparison needs. *)
    ctx_inst (typing Σ) Γ args
      (List.rev (subst_instance u (ind_params mdecl : context))) ->
    (* Require a sort for the instantiated projection type. The other
       premises do not provide one, and the typing boundary needs it for this typing
       rule. *)
    Σ ⨾ Γ ⊢ subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
    (* The stored sort is coherent with the declared field annotation. *)
    eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
    Σ ⨾ Γ ⊢ tProj p u args s c
        : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]

| type_Fix : forall Σ Γ mfix n decl,
    wf_local Σ Γ ->
    fix_guard Σ Γ mfix ->
    nth_error mfix n = Some decl ->
    All_def_type_c (typing Σ) Γ mfix ->
    All_def_body_c (typing Σ) (fix_context mfix) Γ mfix ->
    wf_fixpoint Σ mfix ->
    (* the obligations of the guard ([PCUICFixObligation.v]); for the
       recursor-shaped guard [safechecker/theories/GuardChecker/PCUICStructuralGuard.v],
       the bodies are minor premises of the recursor of the inductive they
       recurse on *)
    All (fun ob => on_obligation (typing Σ) Γ ob) (guard_obligations Σ mfix) ->
    Σ ⨾ Γ ⊢ tFix mfix n : decl.(dtype)

| type_CoFix : forall Σ Γ mfix n decl,
    wf_local Σ Γ ->
    cofix_guard Σ Γ mfix ->
    nth_error mfix n = Some decl ->
    All_def_type_c (typing Σ) Γ mfix ->
    All_def_body_c (typing Σ) (fix_context mfix) Γ mfix ->
    wf_cofixpoint Σ mfix ->
    Σ ⨾ Γ ⊢ tCoFix mfix n : decl.(dtype)

| type_Prim : forall Σ Γ p prim_ty cdecl,
    wf_local Σ Γ ->
    primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
    declared_constant Σ prim_ty cdecl ->
    primitive_invariants (prim_val_tag p) cdecl ->
    primitive_typing_hyps typing Σ Γ p ->
    Σ ⨾ Γ ⊢ tPrim p : prim_type p prim_ty

 (* Change a term's type by conversion at a common sort. Universe raising
    is expressed separately by [type_Up], [type_Raise] and [type_Lower]. *)
 | type_Conv : forall Σ Γ t A B s,
    Σ ⨾ Γ ⊢ t : A ->
    Σ ⨾ Γ ⊢ B : tSort s ->
   convSpec0 typing Σ Γ  A B (tSort s) ->
    Σ ⨾ Γ ⊢ t : B

(** Explicit universe lifts (TO_REVIEW 1.12).  [tUp s s' A] is the code
    [A : tSort s] read as a code of [tSort s'].  [leq_sort] relates SProp to
    SProp, Prop to Prop and Type to Type only, so a lift never changes a
    type's relevance.  The three rules come after [type_Conv] so that proofs
    by induction keep their case order. *)
| type_Up : forall Σ Γ A s s',
    Σ ⨾ Γ ⊢ A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ⨾ Γ ⊢ tUp s s' A : tSort s'

(* Tarski coherence [El (tUp s s' A) = El A], as two rules that move a term
   between the two types without changing it.  [type_Conv] stays conversion
   only; "types equal up to lifts" is the closure of the three rules. *)
| type_Raise : forall Σ Γ t A s s',
    Σ ⨾ Γ ⊢ t : A ->
    Σ ⨾ Γ ⊢ A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ⨾ Γ ⊢ t : tUp s s' A

| type_Lower : forall Σ Γ t A s s',
    Σ ⨾ Γ ⊢ t : tUp s s' A ->
    Σ ⨾ Γ ⊢ A : tSort s ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ⨾ Γ ⊢ t : A

(** The arity lift (TO_REVIEW notes 87 and 88).  [tUpA T s' f] is a family
    [f : T] whose arity [T = Π Δ. tSort s] has a first binder, read as a
    family of codes of [tSort s'].  Its type [arity_up T s'] replaces the
    conclusion; [tUp] is the case of an empty telescope.  The second premise
    sorts the stored arity, so that congruences under a substitution have an
    induction hypothesis for the annotation; the last one types the raised
    arity, so that validity needs no induction on [T].  The side condition
    [arity_relevant] compares the stored codomain sorts of the arity with the
    ones [arity_up] recomputes: none is propositional (TO_REVIEW note 112). *)
| type_UpA : forall Σ Γ na sA sB A B s s' sT sU f,
    Σ ⨾ Γ ⊢ f : tProd na sA sB A B ->
    Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort sT ->
    arity_concl B = Some s ->
    arity_relevant (tProd na sA sB A B) ->
    wf_sort Σ s' ->
    leq_sort (global_ext_constraints Σ) s s' ->
    Σ ⨾ Γ ⊢ arity_up (tProd na sA sB A B) s' : tSort sU ->
    Σ ⨾ Γ ⊢ tUpA (tProd na sA sB A B) s' f : arity_up (tProd na sA sB A B) s'
(** A literal records its named Nat block. Completed shape evidence is
    required here; requested-name selection belongs to the importer/checker.
    The environment's typing justifies the constructor interpretation. *)
| type_Nat : forall Σ Γ key value md (view : literal_nat_rule_view key md),
    wf_local Σ Γ ->
    lookup_env Σ.1 key = Some (InductiveDecl md) ->
    Σ ⨾ Γ ⊢ tNat (mkInd key 0) value : tInd (mkInd key 0) [] []
(** A string literal carries its expansion
    [String.ofList (List.cons Char (Char.ofNat c1) ... (List.nil Char))],
    annotated, read up to lifts and annotations
    ([PCUICEraseAnnotations.string_shape]), and is typed as
    Lean's kernel types it, at [String] when the expansion is.  Its names
    are registered ([string_registered]): they mention no universe
    variable, as Lean's names do, so a universe instance leaves them
    unchanged and maps the expansion only, and they name declared blocks.  The literal and its expansion are
    convertible ([conv_str_view]). *)
| type_Str : forall Σ Γ n p e,
    Σ ⨾ Γ ⊢ e : string_type n ->
    string_registered Σ.1 n ->
    string_shape n p e ->
    Σ ⨾ Γ ⊢ tStr n p e : string_type n

where " Σ ⨾ Γ ⊢ t : T " := (typing Σ Γ t T)
and " Σ ;;; Γ |- t : T " := (typing Σ Γ t T) (only parsing)
and "'wf_local' Σ Γ " := (All_local_env_c (typing Σ) Γ) (only parsing) : typing_rules_scope.
#[local] Close Scope typing_rules_scope.
Derive Signature for typing.

(** Outside the block above, [wf_local Σ Γ] is the generic [All_local_env]
    over judgements. *)
Notation "'wf_local' Σ Γ " := (All_local_env (lift_typing1 (typing Σ)) Γ).

Definition wf_local_of_wf_local_c `{checker_flags} {gc : GuardChecker} {Σ Γ} :
  All_local_env_c (typing Σ) Γ -> wf_local Σ Γ :=
  All_local_env_of_c.

Definition wf_local_c_of_wf_local `{checker_flags} {gc : GuardChecker} {Σ Γ} :
  wf_local Σ Γ -> All_local_env_c (typing Σ) Γ :=
  All_local_env_c_of.

(** The two bundles of a case node carry local contexts as well, in the
    curried form inside [type_Case] and in the generic form everywhere else. *)
Definition case_side_conditions_of_c `{checker_flags} {gc : GuardChecker}
    {Σ Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions (fun Σ Γ => All_local_env_c (typing Σ) Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx.
Proof.
  intros [eqnp wfp cu wfpc convpc ae er ii ncf np ie se].
  exact (case_side_info _ _ _ _ _ _ _ _ _ _ _ eqnp wfp cu
           (wf_local_of_wf_local_c wfpc) convpc ae er ii ncf np ie se).
Defined.

Definition case_side_conditions_c_of `{checker_flags} {gc : GuardChecker}
    {Σ Γ ci p ps mdecl idecl indices predctx} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx ->
  case_side_conditions (fun Σ Γ => All_local_env_c (typing Σ) Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx.
Proof.
  intros [eqnp wfp cu wfpc convpc ae er ii ncf np ie se].
  exact (case_side_info _ _ _ _ _ _ _ _ _ _ _ eqnp wfp cu
           (wf_local_c_of_wf_local wfpc) convpc ae er ii ncf np ie se).
Defined.

Definition case_branch_typing_of_c `{checker_flags} {gc : GuardChecker}
    {Σ Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing (fun Σ Γ => All_local_env_c (typing Σ) Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs.
Proof.
  intros [wfb hbrs].
  constructor; [exact wfb|].
  eapply All2i_impl; [exact hbrs|].
  intros i cdecl br [ebc [hwb hty]].
  exact (ebc, (wf_local_of_wf_local_c hwb, hty)).
Defined.

Definition case_branch_typing_c_of `{checker_flags} {gc : GuardChecker}
    {Σ Γ ci p ps mdecl idecl ptm brs} :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs ->
  case_branch_typing (fun Σ Γ => All_local_env_c (typing Σ) Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs.
Proof.
  intros [wfb hbrs].
  constructor; [exact wfb|].
  eapply All2i_impl; [exact hbrs|].
  intros i cdecl br [ebc [hwb hty]].
  exact (ebc, (wf_local_c_of_wf_local hwb, hty)).
Defined.

(** The typing rules are applied, and their premises used, with the generic
    form at hand: these hints convert at the boundary. *)
#[global] Hint Resolve wf_local_c_of_wf_local case_side_conditions_c_of
  case_branch_typing_c_of : core pcuic.
#[global] Hint Immediate wf_local_of_wf_local_c case_side_conditions_of_c
  case_branch_typing_of_c : core pcuic.

(** A generic derivation given as a term where a rule expects the curried
    form is converted silently. *)
#[warnings="-uniform-inheritance"]
Coercion wf_local_c_of_wf_local : All_local_env >-> All_local_env_c.

(** The fixpoint premises of [type_Fix] and [type_CoFix] are in the curried
    form inside the block, and in the generic form everywhere else. *)
Definition all_def_type_of_c `{checker_flags} {gc : GuardChecker} {Σ Γ mfix} :
  All_def_type_c (typing Σ) Γ mfix -> All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix :=
  All_def_type_of_c.

Definition all_def_type_c_of `{checker_flags} {gc : GuardChecker} {Σ Γ mfix} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix -> All_def_type_c (typing Σ) Γ mfix :=
  All_def_type_c_of.

Definition all_def_body_of_c `{checker_flags} {gc : GuardChecker} {Σ types Γ mfix} :
  All_def_body_c (typing Σ) types Γ mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) types Γ) mfix :=
  All_def_body_of_c.

Definition all_def_body_c_of `{checker_flags} {gc : GuardChecker} {Σ types Γ mfix} :
  All (on_def_body (lift_typing1 (typing Σ)) types Γ) mfix ->
  All_def_body_c (typing Σ) types Γ mfix :=
  All_def_body_c_of.

#[global] Hint Resolve all_def_type_c_of all_def_body_c_of : core pcuic.
#[global] Hint Immediate all_def_type_of_c all_def_body_of_c : core pcuic.

#[warnings="-uniform-inheritance"]
Coercion All_def_type_c_of : All >-> All_def_type_c.
#[warnings="-uniform-inheritance"]
Coercion All_def_body_c_of : All >-> All_def_body_c.

(* ** Notation for typed conversion *)

(* Inside the [convSpec0] inductive the notation leaves the typing relation
   open; from here on it is pinned to [typing].  The notation expands to
   [convSpec0 typing] itself, so a statement written with it is syntactically
   the plain application.  The ASCII forms are still parsed. *)
#[warning="-notation-overridden"]
Notation " Σ ⨾ Γ ⊢ t ≡ u : A " := (@convSpec0 _ _ typing Σ Γ t u A)
  (at level 50, Γ, t, u, A at next level, format "Σ  ⨾  Γ  ⊢  t  ≡  u  :  A") : type_scope.
Notation " Σ ⨾ Γ ⊢ t ≡ u : A " := (@convSpec0 _ _ typing Σ Γ t u A)
  (at level 50, Γ, t, u, A at next level, format "Σ  ⨾  Γ  ⊢  t  ≡  u  :  A").
#[warning="-notation-overridden"]
Notation " Σ ;;; Γ ⊢ t =s u : A " := (@convSpec0 _ _ typing Σ Γ t u A)
  (at level 50, Γ, t, u, A at next level, only parsing) : type_scope.
Notation " Σ ;;; Γ |- t =s u : A " := (@convSpec0 _ _ typing Σ Γ t u A)
  (at level 50, Γ, t, u, A at next level, only parsing) : type_scope.
Notation " Σ ;;; Γ |- t =s u : A " := (@convSpec0 _ _ typing Σ Γ t u A)
  (at level 50, Γ, t, u, A at next level, only parsing).

Lemma meta_conv {cf} {gc : GuardChecker} {Σ Γ t A B} :
    Σ ⨾ Γ ⊢ t : A ->
    A = B ->
    Σ ⨾ Γ ⊢ t : B.
Proof.
  intros h []; assumption.
Qed.

Lemma meta_conv_all {cf} {gc : GuardChecker} {Σ Γ t A Γ' t' A'} :
    Σ ⨾ Γ ⊢ t : A ->
    Γ = Γ' -> t = t' -> A = A' ->
    Σ ⨾ Γ' ⊢ t' : A'.
Proof.
  intros h [] [] []; assumption.
Qed.

(** ** Typechecking of global environments *)

Definition has_nparams npars ty :=
  decompose_prod_n_assum [] npars ty <> None.

Definition unlift_opt_pred (P : global_env_ext -> context -> option term -> term -> Type) :
  (global_env_ext -> context -> term -> term -> Type) :=
  fun Σ Γ t T => P Σ Γ (Some t) T.

Module PCUICTypingDef <: EnvironmentTyping.Typing PCUICTerm PCUICEnvironment PCUICTermUtils PCUICEnvTyping PCUICConversion PCUICConversionParSpec.

  Definition typing := @typing.

End PCUICTypingDef.

Module PCUICDeclarationTyping :=
  EnvironmentTyping.DeclarationTyping
    PCUICTerm
    PCUICEnvironment
    PCUICTermUtils
    PCUICEnvTyping
    PCUICConversion
    PCUICConversionParSpec
    PCUICTypingDef
    PCUICLookup
    PCUICGlobalMaps.
Include PCUICDeclarationTyping.

Inductive welltyped {cf} {gc : GuardChecker} Σ Γ t : Prop :=
| iswelltyped A : Σ ⨾ Γ ⊢ t : A -> welltyped Σ Γ t.

Arguments iswelltyped {cf gc Σ Γ t A} h.

Definition isType_welltyped {cf} {gc : GuardChecker} {Σ} {Γ T}
  : isType Σ Γ T -> welltyped Σ Γ T.
Proof.
  intros [_ [s []]]. now econstructor.
Qed.
Global Hint Resolve isType_welltyped : pcuic.

Definition isTypeRel_welltyped {cf} {gc : GuardChecker} {Σ} {Γ T r}
  : isTypeRel Σ Γ T r -> welltyped Σ Γ T.
Proof.
  intros [_ [s []]]. now econstructor.
Qed.
Global Hint Resolve isTypeRel_welltyped : pcuic.

Definition has_sort_isType {cf} {gc : GuardChecker} {Σ} {Γ T} s
  : Σ ⨾ Γ ⊢ T : tSort s -> isType Σ Γ T.
Proof.
  repeat (eexists; tea).
Defined.
Global Hint Resolve has_sort_isType : pcuic.

Definition has_sort_isTypeRel {cf} {gc : GuardChecker} {Σ} {Γ T} s r
  : isSortRel s r -> Σ ⨾ Γ ⊢ T : tSort s -> isTypeRel Σ Γ T r.
Proof.
  repeat (eexists; tea).
Defined.
Global Hint Resolve has_sort_isTypeRel : pcuic.

Definition isWfArity {cf:checker_flags} {gc : GuardChecker} Σ (Γ : context) T :=
  (isType Σ Γ T × { ctx & { s & Box (destArity [] T = Some (ctx, s)) } }).

Definition tybranches {cf} {gc : GuardChecker} Σ Γ ci mdecl idecl p ps ptm n ctors brs :=
  All2i
  (fun (i : nat) (cdecl : constructor_body) (br : branch term) =>
   (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) *
   (let brctxty := case_branch_type ci mdecl idecl p br ptm i cdecl in
    All_local_env_c (typing Σ) (Γ,,, brctxty.1)
    × Σ;;; Γ,,, brctxty.1 |- bbody br : brctxty.2
      × Σ;;; Γ,,, brctxty.1 |- brctxty.2 : tSort ps)) n ctors brs.

Definition branches_size {cf} {gc : GuardChecker} {Σ Γ ci mdecl idecl p ps ptm brs}
   (typing_size : forall Σ Γ t T, Σ ⨾ Γ ⊢ t : T -> size)
  {n ctors}
  (a : tybranches Σ Γ ci mdecl idecl p ps ptm n ctors brs) : size :=
  (all2i_size _ (fun i x y p =>
    Nat.max
      (All_local_env_c_size (typing_size _) _ p.2.1)
      (Nat.max (typing_size _ _ _ _ p.2.2.1) (typing_size _ _ _ _ p.2.2.2))) a).

(** The walk consumes exactly one argument per assumption of the telescope and
    none per let, so the arguments of a saturated node count its assumptions.
    [type_Ind] and [type_Construct] are where that matters: a node's type is
    read off the arguments, and every closedness or substitution argument about
    it needs their number. *)
Lemma ctx_inst_length {cf : checker_flags} {P Γ args Δ} :
  ctx_inst P Γ args Δ -> #|args| = context_assumptions Δ.
Proof.
  induction 1; cbn; auto.
  - rw IHX /subst_telescope. now len.
  - rw IHX /subst_telescope. now len.
Qed.

Section CtxInstSize.
  Context {cf} {gc : GuardChecker} (typing : global_env_ext -> context -> term -> term -> Type)
  (typing_size : forall {Σ Γ t T}, typing Σ Γ t T -> size).

  Fixpoint ctx_inst_size {Σ Γ args Δ} (c : ctx_inst (typing Σ) Γ args Δ) : size :=
  match c with
  | ctx_inst_nil => 0
  | ctx_inst_ass na s t i inst Δ ty ctxi => (typing_size _ _ _ _ ty) + (ctx_inst_size ctxi)
  | ctx_inst_def na s b t inst Δ ctxi => S (ctx_inst_size ctxi)
  end.
End CtxInstSize.

Section PrimitiveSize.
  Context {cf} {gc : GuardChecker} (typing : global_env_ext -> context -> term -> term -> Type)
  (typing_size : forall {Σ Γ t T}, typing Σ Γ t T -> size).

  Definition primitive_typing_hyps_size Σ Γ p (h : primitive_typing_hyps typing Σ Γ p) : size.
    Proof.
    destruct h.
    - exact 0.
    - exact 0.
    - exact 0.
    - exact (Nat.max (typing_size _ _ _ _ hty) (Nat.max (typing_size _ _ _ _ hdef)
        (all_size _ (fun x p => typing_size _ _ _ _ p) hvalue))).
  Defined.
End PrimitiveSize.

Definition typing_size `{cf : checker_flags} {gc : GuardChecker} {Σ Γ t T} (d : Σ ⨾ Γ ⊢ t : T) : size.
Proof.
  revert Σ Γ t T d.
  fix typing_size 5.
  destruct 1.
  10: destruct c0, c1.
  (* Every typing premise becomes its size; each goal is then built from those
     sizes, from the size of the local context and from the sizes of the nested
     relations.  The sizes are named one goal at a time rather than matched,
     because an annotated rule has several typing premises where the
     unannotated one had a single premise to pick out. *)
  all: repeat match goal with
           | H : typing _ _ _ _ |- _ => apply typing_size in H
    end.
  (* type_Rel, type_Sort *)
  - exact (S (All_local_env_c_size (typing_size _) _ a)).
  - exact (S (All_local_env_c_size (typing_size _) _ a)).
  (* type_Prod, then type_Lambda and type_LetIn, which sort the annotation
     their node carries beside the body *)
  - exact (S (Nat.max d (lift_typing_size (typing_size _ _) _ l))).
  - exact (S (Nat.max (Nat.max d1 d2)
                (lift_typing_size (typing_size _ _) _ l))).
  - exact (S (Nat.max (Nat.max d1 d2)
                (lift_typing_size (typing_size _ _) _ l))).
  (* type_App: the binder's judgement, the codomain, the head and the argument *)
  - exact (S (Nat.max (lift_typing_size (typing_size _ _) _ l)
                (Nat.max d1 (Nat.max d2 d3)))).
  (* type_Const *)
  - exact (S (S (All_local_env_c_size (typing_size _) _ a))).
  (* type_Ind and type_Construct: the arguments fill the declaration's
     telescope, so their walk is a premise and its size has to be dominated.
     The walk is picked out by its type rather than by the name Rocq gives it,
     which moves whenever a premise is added. *)
  - match goal with c : ctx_inst _ _ _ _ |- _ =>
      exact (S (S (Nat.max (All_local_env_c_size (typing_size _) _ a)
                     (ctx_inst_size _ typing_size c)))) end.
  - match goal with c : ctx_inst _ _ _ _ |- _ =>
      exact (S (S (Nat.max (All_local_env_c_size (typing_size _) _ a)
                     (ctx_inst_size _ typing_size c)))) end.
  (* type_Case *)
  - exact (S (Nat.max (All_local_env_c_size (typing_size _) _ wf_pctx)
      (Nat.max (ctx_inst_size _ typing_size ind_inst)
        (Nat.max d2 (Nat.max d3
          (Nat.max (branches_size typing_size brs_ty) d4)))))).
  (* type_Proj: the scrutinee, the walk over the node's parameters and the sort
     of the projected type *)
  - match goal with c : ctx_inst _ _ _ _ |- _ =>
      exact (S (Nat.max (ctx_inst_size _ typing_size c) (Nat.max d2 d3))) end.
  (* type_Fix, type_CoFix *)
  - exact (S (Nat.max
      (Nat.max (All_local_env_c_size (typing_size _) _ a) (All_def_type_c_size (typing_size Σ) _ _ a0))
      (Nat.max (All_def_body_c_size (typing_size Σ) _ _ _ a1)
        (all_size _ (fun x p => Nat.max (typing_size _ _ _ _ p.1) (typing_size _ _ _ _ p.2)) a2)))).
  - exact (S (Nat.max
      (Nat.max (All_local_env_c_size (typing_size _) _ a) (All_def_type_c_size (typing_size Σ) _ _ a0))
      (All_def_body_c_size (typing_size Σ) _ _ _ a1))).
  (* type_Prim: the local context and the components of the value *)
  - match goal with h : primitive_typing_hyps _ _ _ _ |- _ =>
      exact (S (Nat.max (All_local_env_c_size (typing_size _) _ a)
                 (primitive_typing_hyps_size _ typing_size _ _ _ h))) end.
  (* type_Conv *)
  - exact (S (Nat.max d1 d2)).
  (* type_Up, type_Raise, type_Lower *)
  - match goal with H : size |- _ => exact (S H) end.
  - match goal with H1 : size, H2 : size |- _ => exact (S (Nat.max H1 H2)) end.
  - match goal with H1 : size, H2 : size |- _ => exact (S (Nat.max H1 H2)) end.
  (* type_UpA *)
  - match goal with H1 : size, H2 : size, H3 : size |- _ => exact (S (Nat.max H1 (Nat.max H2 H3))) end.
  (* A literal depends on its local context and completed declaration. *)
  - exact (S (S (All_local_env_c_size (typing_size _) _ a))).
  (* type_Str: the expansion *)
  - match goal with H : size |- _ => exact (S H) end.
Defined.

Lemma typing_size_pos `{checker_flags} {gc : GuardChecker} {Σ Γ t T} (d : Σ ⨾ Γ ⊢ t : T) : typing_size d > 0.
Proof.
  induction d; try destruct c0, c1; simpl; try lia.
Qed.

(** The arity an arity lift is typed along is relevant (TO_REVIEW note 112). *)
Lemma typing_tUpA_relevant `{checker_flags} {gc : GuardChecker} {Σ Γ T s' f X} :
  Σ ⨾ Γ ⊢ tUpA T s' f : X -> arity_relevant T.
Proof.
  intro h. remember (tUpA T s' f) as t eqn:e.
  induction h; try discriminate; try exact (IHh1 e).
  injection e; intros; subst. assumption.
Qed.

(** ** The size of a global environment

    A declaration weighs one, PLUS one for each constructor and each projection
    that it declares.

    Counting those is what makes the induction of [typing_ind_env_app_size] go
    through.  A constructor's type, its arguments and its indices are typed in
    [arities_env Σ kn mdecl], the environment [Σ] extended with the block under
    [kn] and with every constructor and projection REMOVED, and that environment
    has exactly as many declarations as the one that declares the block itself.
    Under this measure it is strictly smaller, because a block one of whose
    constructors is being looked at has at least one.  A measure counting
    declarations alone could not separate the two, and no measure can: for a
    block with neither a constructor nor a projection, [arities_decl mdecl] IS
    [mdecl], and that is exactly the case where there is nothing to recurse
    into. *)
Definition ind_body_weight (idecl : one_inductive_body) : size :=
  #|idecl.(ind_ctors)| + #|idecl.(ind_projs)|.

Fixpoint ind_bodies_weight (bodies : list one_inductive_body) : size :=
  match bodies with
  | [] => 0
  | idecl :: bodies => ind_body_weight idecl + ind_bodies_weight bodies
  end.

Definition global_decl_weight (d : global_decl) : size :=
  match d with
  | ConstantDecl _ => 0
  | InductiveDecl mdecl => ind_bodies_weight mdecl.(ind_bodies)
  end.

Fixpoint global_declarations_size (Σ : global_declarations) : size :=
  match Σ with
  | [] => 1
  | d :: Σ => S (global_decl_weight d.2 + global_declarations_size Σ)
  end.

Definition globenv_size (Σ : global_env) : size :=
  global_declarations_size Σ.(declarations).

Lemma ind_bodies_weight_arities bodies :
  ind_bodies_weight (map arities_body bodies) = 0.
Proof.
  induction bodies as [|idecl bodies ih]; [reflexivity|].
  change (ind_bodies_weight (arities_body idecl :: map arities_body bodies))
    with (ind_body_weight (arities_body idecl)
          + ind_bodies_weight (map arities_body bodies)).
  unfold ind_body_weight, arities_body. cbn. exact ih.
Qed.

Lemma ind_body_weight_nth_error bodies n idecl :
  nth_error bodies n = Some idecl ->
  ind_body_weight idecl <= ind_bodies_weight bodies.
Proof.
  revert n. induction bodies as [|b bodies ih]; intros n e.
  - destruct n; discriminate e.
  - change (ind_bodies_weight (b :: bodies))
      with (ind_body_weight b + ind_bodies_weight bodies).
    destruct n as [|n]; cbn in e.
    + injection e as <-. lia.
    + specialize (ih _ e). lia.
Qed.

(** Declaring a block's arities in place of the block is a strict decrease, as
    soon as the block has a constructor to look at. *)
Lemma global_declarations_size_arities Σdecls kn mdecl nb idecl nc cdecl :
  nth_error mdecl.(ind_bodies) nb = Some idecl ->
  nth_error idecl.(ind_ctors) nc = Some cdecl ->
  global_declarations_size ((kn, InductiveDecl (arities_decl mdecl)) :: Σdecls) <
  global_declarations_size ((kn, InductiveDecl mdecl) :: Σdecls).
Proof.
  intros hb hc. cbn. rw ind_bodies_weight_arities.
  pose proof (ind_body_weight_nth_error _ _ _ hb) as hle.
  apply nth_error_Some_length in hc.
  rw /ind_body_weight in hle. lia.
Qed.

(** To get a good induction principle for typing derivations,
     we need:
    - size of the global_env_ext, including size of the global declarations in it
    - size of the derivation. *)

Arguments lexprod [A B].

(** We make these well-formedness conditions type-classes as they are genrally
    globally available. *)
(** The positivity criterion is a parameter of the whole development, like
    the guard condition. The production instance is opt-in, in
    [PCUICPositivityDefault]. *)
Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion}.

Definition wf `{checker_flags} {gc : GuardChecker} := on_global_env (lift_typing typing).
Existing Class wf.

#[local] Hint Mode wf + + + : typeclass_instances.

Lemma wf_env_non_var_levels (Σ : global_env) `{checker_flags} {gc : GuardChecker} (hΣ : ∥ wf Σ ∥) :
  LS.For_all (negb ∘ Level.is_var) (PCUICLookup.global_levels Σ).
Proof. destruct hΣ as [[[Hglob] decls]]. now destruct Hglob as [_ [? _]]. Qed.

Definition wf_ext `{checker_flags} {gc : GuardChecker} := on_global_env_ext (lift_typing typing).
Existing Class wf_ext.
#[local] Hint Mode wf_ext + + + : typeclass_instances.
Lemma wf_ext_wf {cf:checker_flags} {gc : GuardChecker} Σ : wf_ext Σ -> wf Σ.

Proof. intro H; apply H. Qed.
#[global]
Existing Instance wf_ext_wf.
Coercion wf_ext_wf : wf_ext >-> wf.
#[local] Hint Resolve wf_ext_wf : core.

Lemma wf_ext_consistent {cf:checker_flags} {gc : GuardChecker} Σ :
  wf_ext Σ -> consistent Σ.
Proof. intros [_ [hu]]. destruct hu as [_ [_ consistent]]. exact consistent. Qed.
#[local] Hint Resolve wf_ext_consistent : core.

(** ** The environment a constructor is typed in is well formed

    A constructor's type names its block, so [on_ctype], [on_cargs] and
    [on_cindices] are stated at [arities_env Σ kn mdecl]: [Σ] with the block's
    ARITIES declared, that is with every constructor and projection removed.
    Every result that reads one of those fields therefore has to know that this
    environment is well formed, starting with the induction principle over
    typing derivations, which recurses into it.

    Nothing of substance is needed for that: each field of [on_ind_body] either
    speaks of data that [arities_body] keeps unchanged, or is about the
    constructors and projections, which it removes. Absent metadata forbids
    elimination without introducing an additional elimination class. *)
Lemma on_ind_body_arities `{cf : checker_flags} {gc : GuardChecker} {Σ mind mdecl i idecl} :
  on_ind_body (lift_typing typing) Σ mind mdecl i idecl ->
  on_ind_body (lift_typing typing) Σ mind (arities_decl mdecl) i
    (arities_body idecl).
Proof.
  intro X.
  (* Only [ind_cunivs] is given here, so that the record's parameters are fixed
     by the goal rather than by the type of a transferred field. *)
  refine {| ind_cunivs := [] |}.
  (* The fields [arities_body] keeps are transferred as they are: a projection
     out of the rebuilt record is convertible to the original one. *)
  - exact X.(ind_arity_eq).
  - exact X.(ind_type_sort_eq).
  - exact X.(onArity).
  - constructor.
  - exact tt.
  - (* No constructor sorts need checking, and no elimination is permitted. *)
    unfold check_ind_sorts. cbn.
    split; [constructor; right; split; reflexivity|].
    constructor. destruct Sort.to_family; constructor.
  - exact X.(ind_relevance_compat).
Qed.

Lemma on_inductive_arities `{cf : checker_flags} {gc : GuardChecker} {Σ mind mdecl} :
  on_inductive (lift_typing typing) Σ mind mdecl ->
  on_inductive (lift_typing typing) Σ mind (arities_decl mdecl).
Proof.
  intros [onI onP onN onV onNR _]. constructor;
    [|exact onP|exact onN|exact (pcuic_inductive_variance_ok_arities_decl _ _ onV)|exact onNR|left; apply arities_decl_idempotent].
  cbn. apply forall_nth_error_Alli. intros i x hx.
  rw nth_error_map in hx.
  destruct (nth_error mdecl.(ind_bodies) i) as [idecl|] eqn:e; cbn in hx;
    [|discriminate hx].
  injection hx as <-.
  exact (on_ind_body_arities (Alli_nth_error _ _ _ _ _ _ onI e)).
Qed.

Lemma wf_arities_env `{cf : checker_flags} {gc : GuardChecker} {univs retro Σdecls kn mdecl} :
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro Σdecls ->
  fresh_global kn Σdecls ->
  on_udecl univs (ind_universes mdecl) ->
  on_inductive (lift_typing typing)
    (mk_global_env univs Σdecls retro, ind_universes mdecl) kn mdecl ->
  wf (arities_env (mk_global_env univs Σdecls retro, ind_universes mdecl)
        kn mdecl).1.
Proof.
  intros hu hd hfresh hudecl X.
  split; [exact (box hu)|]. cbn. constructor; [exact hd|]. constructor.
  - exact hfresh.
  - exact hudecl.
  - exact (on_inductive_arities X).
Qed.

Lemma wf_local_app_l `{checker_flags} {gc : GuardChecker} Σ (Γ Γ' : context) : wf_local Σ (Γ ,,, Γ') -> wf_local Σ Γ.
Proof.
  induction Γ'. auto.
  simpl. intros H'; inv H'; eauto.
Defined.
#[local] Hint Immediate wf_local_app_l : wf.

Lemma typing_wf_local `{cf : checker_flags} {gc : GuardChecker} {Σ} {Γ t T} :
  Σ ⨾ Γ ⊢ t : T -> wf_local Σ Γ.
Proof.
  revert Σ Γ t T.
  fix f 5.
  destruct 1;
    try match goal with
        | a : All_local_env_c _ _ |- _ => exact (All_local_env_of_c a)
        end; eauto.
  all: exact (f _ _ _ _ l.2.π2.1).
Defined.

Lemma lift_typing_wf_local `{cf : checker_flags} {gc : GuardChecker} {Σ} {Γ j} :
  lift_typing typing Σ Γ j -> wf_local Σ Γ.
Proof.
  destruct 1 as (_ & s & Hs & _).
  now apply typing_wf_local in Hs.
Defined.

#[local] Hint Extern 4 (wf_local _ ?Γ) =>
  match goal with
  | [ H : typing _ _ _ _ |- _ ] => exact (typing_wf_local H)
  | [ H : PCUICTypingDef.typing _ _ _ _ _ |- _ ] => exact (typing_wf_local H)
  | [ H : lift_typing0 (typing _ _) _ |- _ ] => exact (lift_typing_wf_local H)
  | [ H : PCUICEnvTyping.lift_typing (typing _ _) _ |- _ ] => exact (lift_typing_wf_local H)
  end : pcuic.

#[local] Hint Resolve typing_wf_local : wf.

#[local] Hint Resolve lift_typing_wf_local : wf.

Definition env_prop `{checker_flags} {gc : GuardChecker} (P : forall Σ Γ t T, Type) (Pj : forall Σ Γ j, Type) (PΓ : forall Σ Γ, Type) :=
  forall Σ (wfΣ : wf Σ.1) Γ t T (ty : Σ ;;; Γ |- t : T),
  on_global_env Pj Σ.1 * (PΓ Σ Γ * P Σ Γ t T).

Lemma env_prop_typing `{checker_flags} {gc : GuardChecker} {P Pj PΓ} : env_prop P Pj PΓ ->
  forall Σ (wfΣ : wf Σ.1) (Γ : context) (t T : term),
    Σ ⨾ Γ ⊢ t : T -> P Σ Γ t T.
Proof. intros. now apply X. Qed.

Lemma type_Type0_wf `{checker_flags} {gc : GuardChecker} Σ Γ : wf_local Σ Γ ->
  Σ ⨾ Γ ⊢ tSort Sort.type0 : tSort (Sort.super Sort.type0).
Proof.
  intro wfΓ. apply type_Sort; [exact (wf_local_c_of_wf_local wfΓ)|].
  intros l hin%LevelExprSet.singleton_spec. subst l.
  apply global_ext_levels_InSet.
Defined.

Lemma env_prop_wf_local `{checker_flags} {gc : GuardChecker} {P Pj PΓ} : env_prop P Pj PΓ ->
  forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ), PΓ Σ Γ.
Proof. intros.
  pose (type_Type0_wf _ _ wfΓ).
  now destruct (X _ wfΣ _ _ _ t) as [? [? ?]].
Qed.

Lemma type_Type0 `{checker_flags} {gc : GuardChecker} Σ :
  Σ ⨾ [] ⊢ tSort Sort.type0 : tSort (Sort.super Sort.type0).
Proof.
  apply type_Type0_wf. constructor.
Defined.

Lemma env_prop_sigma `{checker_flags} {gc : GuardChecker} {P Pj PΓ} : env_prop P Pj PΓ ->
  forall (Σ : global_env) (wfΣ : wf Σ), on_global_env Pj Σ.
Proof.
  intros. red in X. eapply (X (empty_ext Σ)).
  apply wfΣ.
  apply type_Type0.
Defined.

Lemma typing_wf_local_size `{cf : checker_flags} {gc : GuardChecker} {Σ} {Γ t T}
      (d :Σ ⨾ Γ ⊢ t : T) :
  All_local_env_size (@typing_size _ _ _) _ (typing_wf_local d) < typing_size d.
Proof.
  revert Σ Γ t T d. fix f 5.
  induction d; try destruct c0, c1; simpl;
  change (fun Γ t T (Hty : Σ;;; Γ |- t : T) => typing_size Hty) with (@typing_size cf gc Σ);
  rw ?All_local_env_size_of_c; try lia.
  all: try match goal with
    | l : lift_typing0 _ _ |- _ =>
        pose proof (f _ _ _ _ l.2.π2.1); unfold lift_sorting_size; cbn in *; lia
    end.
  all: try solve [match goal with d : _ ;;; _ |- _ : tProd _ _ _ _ _ |- _ =>
    pose proof (f _ _ _ _ d); cbn in *; lia end].
  pose proof (f _ _ _ _ d4) as IHd4; cbn in *.
  pose proof (Nat.le_max_r (branches_size (@typing_size cf gc) brs_ty) (typing_size d4)) as h1.
  pose proof (Nat.le_max_r (typing_size d3)
    (Nat.max (branches_size (@typing_size cf gc) brs_ty) (typing_size d4))) as h2.
  pose proof (Nat.le_max_r (typing_size d2)
    (Nat.max (typing_size d3)
      (Nat.max (branches_size (@typing_size cf gc) brs_ty) (typing_size d4)))) as h3.
  pose proof (Nat.le_max_r (ctx_inst_size typing (@typing_size cf gc) ind_inst)
    (Nat.max (typing_size d2)
      (Nat.max (typing_size d3)
        (Nat.max (branches_size (@typing_size cf gc) brs_ty) (typing_size d4))))) as h4.
  pose proof (Nat.le_max_r
    (All_local_env_c_size (@typing_size cf gc Σ)
      (Γ,,, case_predicate_context ci mdecl idecl p) wf_pctx)
    (Nat.max (ctx_inst_size typing (@typing_size cf gc) ind_inst)
      (Nat.max (typing_size d2)
        (Nat.max (typing_size d3)
          (Nat.max (branches_size (@typing_size cf gc) brs_ty) (typing_size d4)))))) as h5.
  apply Nat.lt_succ_r.
  etransitivity; [exact (Nat.lt_le_incl _ _ IHd4)|].
  etransitivity; [exact h1|].
  etransitivity; [exact h2|].
  etransitivity; [exact h3|].
  etransitivity; [exact h4|].
  exact h5.
Qed.

(** Lifting an argument walk to the conjoined relation, given the induction
    hypothesis at every derivation the walk is no larger than.  The three
    saturated premises need exactly this: [type_Ind]'s and [type_Construct]'s
    walks over the node's arguments, and [ind_inst] of [case_side_conditions],
    which is the same walk for the scrutinee's type. *)
Lemma ctx_inst_Prop_conj `{cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {P Γ args Δ}
  (c : ctx_inst (typing Σ) Γ args Δ) :
  (forall Γ' t T (Hty : Σ ⨾ Γ' ⊢ t : T),
      typing_size Hty <= ctx_inst_size _ (@typing_size cf gc) c ->
      P Σ Γ' t T) ->
  ctx_inst (Prop_conj typing P Σ) Γ args Δ.
Proof.
  induction c as [|na s t i inst Δ Hty c ih|na s b t inst Δ c ih]; intro IH.
  - constructor.
  - constructor.
    + split; [exact Hty|]. apply (IH _ _ _ Hty). cbn. lia.
    + apply ih. intros Γ' v V Hv Hle. apply (IH _ _ _ Hv). cbn. lia.
  - constructor. apply ih. intros Γ' v V Hv Hle. apply (IH _ _ _ Hv). cbn. lia.
Qed.

(** This induction principle supplies hypotheses for global declarations,
   local contexts, and application spines. Use the specialized
   [typing_ind_env] below when application heads need no separate treatment. *)

Lemma typing_ind_env_app_size `{cf : checker_flags} {gc : GuardChecker} :
 forall (P : global_env_ext -> context -> term -> term -> Type)
        (Pj : global_env_ext -> context -> judgment -> Type)
        (Pdecl := fun Σ Γ wfΓ t T tyT => P Σ Γ t T)
        (PΓ : global_env_ext -> context -> Type),

   (forall Σ (wfΣ : wf Σ) (Γ : context) (* (wfΓ : wf_local Σ Γ) *) j,
        lift_typing_conj (typing Σ) (P Σ) Γ j -> Pj Σ Γ j) ->

   (forall Σ (wfΣ : wf Σ.1)  (Γ : context) (wfΓ : wf_local Σ Γ),
        All_local_env_over (typing Σ) (Pdecl Σ) Γ wfΓ -> All_local_env (Pj Σ) Γ -> PΓ Σ Γ) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (n : nat) decl,
       nth_error Γ n = Some decl ->
       PΓ Σ Γ ->
       P Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (u : sort),
       PΓ Σ Γ ->
       wf_sort Σ u ->
       P Σ Γ (tSort u) (tSort (Sort.super u))) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (na : aname) (t b : term) (s1 s2 : sort),
       PΓ Σ Γ ->
       lift_typing typing Σ Γ (j_vass_s na t s1) ->
       Pj Σ Γ (j_vass_s na t s1) ->
       Σ ⨾ Γ,, vass na s1 t ⊢ b : tSort s2 ->
       P Σ (Γ,, vass na s1 t) b (tSort s2) ->
       P Σ Γ (tProd na s1 s2 t b) (tSort (Sort.sort_of_product s1 s2))) ->

   (* An annotated lambda records its codomain, so sorting that codomain is a
      premise of [type_Lambda] and hence a hypothesis here. *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (na : aname)
           (t b bty : term) (s1 s2 : sort),
       PΓ Σ Γ ->
       lift_typing typing Σ Γ (j_vass_s na t s1) ->
       Pj Σ Γ (j_vass_s na t s1) ->
       Σ ⨾ Γ,, vass na s1 t ⊢ bty : tSort s2 ->
       P Σ (Γ,, vass na s1 t) bty (tSort s2) ->
       Σ ⨾ Γ,, vass na s1 t ⊢ b : bty ->
       P Σ (Γ,, vass na s1 t) b bty ->
       P Σ Γ (tLambda na s1 s2 t bty b) (tProd na s1 s2 t bty)) ->

   (* A let is typed by its zeta reduct, as [type_LetIn] says, and it sorts the
      body's type, which the node records. *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (na : aname)
           (b b_ty b' b'_ty : term) (s s' : sort),
       PΓ Σ Γ ->
       lift_typing typing Σ Γ
         (Judge (Some b) b_ty (Some s) (Some na.(binder_relevance))) ->
       Pj Σ Γ (Judge (Some b) b_ty (Some s) (Some na.(binder_relevance))) ->
       Σ ⨾ Γ,, vdef na s b b_ty ⊢ b'_ty : tSort s' ->
       P Σ (Γ,, vdef na s b b_ty) b'_ty (tSort s') ->
       Σ ⨾ Γ,, vdef na s b b_ty ⊢ b' : b'_ty ->
       P Σ (Γ,, vdef na s b b_ty) b' b'_ty ->
       P Σ Γ (tLetIn na s b b_ty b' b'_ty) (b'_ty {0 := b})) ->

   (* [type_App] replaced the product's typing by the two premises it is built
      from, so the stronger induction hypothesis is bounded by the head's size
      and by those two.  The domain's premise is the binder's judgement, so its
      size is the judgement's. *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t : term)
           na A B sA sB u,
       PΓ Σ Γ ->
       forall (HA : lift_typing typing Σ Γ (j_vass_s na A sA)),
         Pj Σ Γ (j_vass_s na A sA) ->
       forall (HB : Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB),
         P Σ (Γ ,, vass na sA A) B (tSort sB) ->
       forall (Ht : Σ ⨾ Γ ⊢ t : tProd na sA sB A B),
         P Σ Γ t (tProd na sA sB A B) ->

       (* Give a stronger induction hypothesis allowing to crawl under applications *)
       (forall t' T' (Ht' : Σ ⨾ Γ ⊢ t' : T'),
          typing_size Ht' <=
            max (typing_size Ht)
              (max (lift_typing_size (@typing_size _ _ _ _) _ HA) (typing_size HB)) ->
          P Σ Γ t' T') ->

       Σ ⨾ Γ ⊢ u : A -> P Σ Γ u A ->
       P Σ Γ (tApp na sA sB A B t u) (B{0 := u})) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) cst u (decl : constant_body),
       on_global_env Pj Σ.1 ->
       PΓ Σ Γ ->
       declared_constant Σ.1 cst decl ->
       consistent_instance_ext Σ decl.(cst_universes) u ->
       P Σ Γ (tConst cst u) (cst_type decl)@[u]) ->

   (* The two saturated nodes carry a walk over their arguments, so the
      hypothesis carries it at the conjoined relation, as [ind_inst] is carried
      in the case below. *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (ind : inductive) u args
         mdecl idecl (isdecl : declared_inductive Σ.1 ind mdecl idecl),
       on_global_env Pj Σ.1 ->
       PΓ Σ Γ ->
       consistent_instance_ext Σ mdecl.(ind_universes) u ->
       ctx_inst (Prop_conj typing P Σ) Γ args
         (List.rev (ind_telescope mdecl idecl u)) ->
       P Σ Γ (tInd ind u args) (tSort (idecl.(ind_sort)@[u]))) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (ind : inductive) (i : nat) u args
           mdecl idecl cdecl (isdecl : declared_constructor Σ.1 (ind, i) mdecl idecl cdecl),
       on_global_env Pj Σ.1 ->
       PΓ Σ Γ ->
       consistent_instance_ext Σ mdecl.(ind_universes) u ->
       ctx_inst (Prop_conj typing P Σ) Γ args
         (List.rev (cstr_telescope ind mdecl cdecl u)) ->
       P Σ Γ (tConstruct ind i u args) (cstr_node_type ind mdecl cdecl u args)) ->

     (forall (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context) (wfΓ : wf_local Σ Γ),
      forall (ci : case_info) p c brs indices ps mdecl idecl
        (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl),
        on_global_env Pj Σ.1 ->
        PΓ Σ Γ ->
        mdecl.(ind_npars) = ci.(ci_npar) ->
        eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
        let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
        wf_predicate mdecl idecl p ->
        consistent_instance_ext Σ (ind_universes mdecl) p.(puinst) ->
        forall pret : Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps,
        P Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
        wf_local Σ (Γ ,,, predctx) ->
        PΓ Σ (Γ ,,, predctx) ->
        is_allowed_ind_elimination idecl.(ind_kelim) ps ->
        isSortRel ps ci.(ci_relevance) ->
        ctx_inst (Prop_conj typing P Σ) Γ (p.(pparams) ++ indices)
          (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
        Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
        P Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
        isCoFinite mdecl.(ind_finite) = false ->
        let ptm := case_motive predctx p in
        wf_branches idecl brs ->
        All2i (fun i cdecl br =>
          (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) ×
          let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
          (PΓ Σ (Γ ,,, brctxty.1) ×
          (Prop_conj typing P Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2) ×
          (Prop_conj typing P Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps)))) 0 idecl.(ind_ctors) brs ->
        eta_record idecl = false ->
        p.(pindices) = indices ->
        p.(psort) = ps ->
        Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
        P Σ Γ (case_type predctx p indices c) (tSort ps) ->
        P Σ Γ (tCase ci p c brs) (case_type predctx p indices c)) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (p : projection) (c : term) u
         mdecl idecl cdecl pdecl (isdecl : declared_projection Σ.1 p mdecl idecl cdecl pdecl) args s,
       on_global_env Pj Σ.1 -> PΓ Σ Γ ->
       consistent_instance_ext Σ mdecl.(ind_universes) u ->
       Σ ⨾ Γ ⊢ c : tInd p.(proj_ind) u args ->
       P Σ Γ c (tInd p.(proj_ind) u args) ->
       #|args| = ind_npars mdecl ->
       ctx_inst (Prop_conj typing P Σ) Γ args
         (List.rev (ind_params mdecl : context)@[u]) ->
       Σ ⨾ Γ ⊢ subst0 (c :: List.rev args)
                    pdecl.(proj_type)@[u] : tSort s ->
       P Σ Γ (subst0 (c :: List.rev args)
                pdecl.(proj_type)@[u]) (tSort s) ->
       eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
       P Σ Γ (tProj p u args s c)
             (subst0 (c :: List.rev args)
                pdecl.(proj_type)@[u])) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (mfix : mfixpoint) (n : nat) decl,
       let types := fix_context mfix in
       fix_guard Σ Γ mfix ->
       nth_error mfix n = Some decl ->
       PΓ Σ (Γ ,,, types) ->
       All (on_def_type (lift_typing typing Σ) Γ) mfix ->
       All (on_def_type (Pj Σ) Γ) mfix ->
       All (on_def_body (lift_typing typing Σ) types Γ) mfix ->
       All (on_def_body (Pj Σ) types Γ) mfix ->
       wf_fixpoint Σ mfix ->
       All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
       All (on_obligation (P Σ) Γ) (guard_obligations Σ mfix) ->
       P Σ Γ (tFix mfix n) decl.(dtype)) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (mfix : mfixpoint) (n : nat) decl,
       let types := fix_context mfix in
       cofix_guard Σ Γ mfix ->
       nth_error mfix n = Some decl ->
       PΓ Σ (Γ ,,, types) ->
       All (on_def_type (lift_typing typing Σ) Γ) mfix ->
       All (on_def_type (Pj Σ) Γ) mfix ->
       All (on_def_body (lift_typing typing Σ) types Γ) mfix ->
       All (on_def_body (Pj Σ) types Γ) mfix ->
       wf_cofixpoint Σ mfix ->
       P Σ Γ (tCoFix mfix n) decl.(dtype)) ->


   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) p prim_ty cdecl,
       PΓ Σ Γ ->
       primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
       declared_constant Σ prim_ty cdecl ->
       primitive_invariants (prim_val_tag p) cdecl ->
       primitive_typing_hyps typing Σ Γ p ->
       primitive_typing_hyps P Σ Γ p ->
       P Σ Γ (tPrim p) (prim_type p prim_ty)) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t A B : term) s,
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ t : A ->
       P Σ Γ t A ->
       Σ ⨾ Γ ⊢ B : tSort s ->
       P Σ Γ B (tSort s) ->
       Σ ⨾ Γ ⊢ A ≡ B : tSort s ->
       P Σ Γ t B) ->

   (* type_Up, type_Raise, type_Lower *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (A : term) (s s' : sort),
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ A : tSort s ->
       P Σ Γ A (tSort s) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       P Σ Γ (tUp s s' A) (tSort s')) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t A : term) (s s' : sort),
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ t : A ->
       P Σ Γ t A ->
       Σ ⨾ Γ ⊢ A : tSort s ->
       P Σ Γ A (tSort s) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       P Σ Γ t (tUp s s' A)) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t A : term) (s s' : sort),
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ t : tUp s s' A ->
       P Σ Γ t (tUp s s' A) ->
       Σ ⨾ Γ ⊢ A : tSort s ->
       P Σ Γ A (tSort s) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       P Σ Γ t A) ->

   (* type_UpA *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) na sA sB A B s s' sT sU f,
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ f : tProd na sA sB A B ->
       P Σ Γ f (tProd na sA sB A B) ->
       Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort sT ->
       P Σ Γ (tProd na sA sB A B) (tSort sT) ->
       arity_concl B = Some s ->
       arity_relevant (tProd na sA sB A B) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       Σ ⨾ Γ ⊢ arity_up (tProd na sA sB A B) s' : tSort sU ->
       P Σ Γ (arity_up (tProd na sA sB A B)  s') (tSort sU) ->
       P Σ Γ (tUpA (tProd na sA sB A B) s' f) (arity_up (tProd na sA sB A B) s')) ->
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ)
       key value md (view : literal_nat_rule_view key md),
       on_global_env Pj Σ.1 -> PΓ Σ Γ ->
       lookup_env Σ.1 key = Some (InductiveDecl md) ->
       P Σ Γ (tNat (mkInd key 0) value) (tInd (mkInd key 0) [] [])) ->
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) n p e,
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ e : string_type n -> P Σ Γ e (string_type n) ->
       string_registered Σ.1 n -> string_shape n p e ->
       P Σ Γ (tStr n p e) (string_type n)) ->

      env_prop P Pj PΓ.
Proof.
  intros P Pj Pdecl PΓ.
  intros Xj XΓ X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 XUp XRaise XLower XUpA XNat XStr Σ wfΣ Γ t T H.
  (* NOTE (Danil): while porting to 8.9, I had to split original "pose" into 2 pieces,
    otherwise it takes forever to execure the "pose", for some reason *)
  pose proof (@Fix_F { Σ & { wfΣ : wf Σ.1 & { Γ & { t & { T & Σ ;;; Γ |- t : T }}}}}) as p0.
  specialize (p0 (PCUICUtils.dlexprod (precompose lt (fun Σ => globenv_size (fst Σ)))
                            (fun Σ => precompose lt (fun x => typing_size x.π2.π2.π2.π2)))) as p.
  set (foo := (Σ; wfΣ; Γ; t; _; H) : { Σ & { wfΣ : wf Σ.1 & { Γ & { t & { T & Σ ;;; Γ |- t : T }}}}}).
  change Σ with foo.π1.
  change Γ with foo.π2.π2.π1.
  change t with foo.π2.π2.π2.π1.
  change T with foo.π2.π2.π2.π2.π1.
  change H with foo.π2.π2.π2.π2.π2.
  revert foo.
  match goal with
    |- let foo := _ in @?P foo => specialize (p (fun x => P x))
  end.
  forward p; [ | apply p; apply PCUICUtils.wf_dlexprod; intros; apply wf_precompose; apply lt_wf].
  clear p.
  clear Σ wfΣ Γ t T H.
  intros (Σ & wfΣ & Γ & t & t0 & H). simpl.
  intros IH. simpl in IH.
  split.
  - clear X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 XUp XRaise XLower XUpA.
    destruct Σ as [Σ φ].
    red. cbn. do 2 red in wfΣ. cbn in wfΣ.
    destruct Σ as [univs Σ]; cbn in *.
    set (Σg:= {| universes := univs; declarations := Σ |}) in *.
    destruct wfΣ as [ongu o]; split => //.
    unfold Σg in ongu |- *; cbn in ongu.
    cbn in o |- *.
    destruct o. { constructor. }
    rename o0 into Xg.
    set (wfΣ := (ongu, o) : on_global_env (lift_typing typing) {| universes := univs; declarations := Σ |}).
    set (Σ':= {| universes := univs; declarations := Σ |}) in *.
    destruct Xg.
    rename on_global_decl_d into Xg.
    constructor; auto; try constructor; auto.
    * unshelve eset (IH' := IH ((Σ', udecl); (wfΣ; []; (tSort Sort.type0); _; _))).
      shelve. simpl. apply type_Type0.
      forward IH'. constructor 1; cbn. lia.
      apply IH'; auto.

    * simpl. simpl in *.
      destruct d.
      + destruct Xg as [Xg Xq]. split; [|exact Xq]. apply Xj; tas.
        apply lift_typing_impl with (1 := Xg); intros ?? HT. split; tas.
        specialize (IH ((Σ', udecl); wfΣ; _; _; _; HT)).
        forward IH; [constructor 1; simpl; subst Σ' Σg; cbn; lia|].
        apply IH.
      + red in Xg.
        (* The environment [arities_env] a constructor's type, arguments and
           indices are typed in is well formed, whatever the block. *)
        assert (wfar : wf (arities_env (Σ', udecl) kn m).1)
          by (subst Σ' udecl;
              exact (wf_arities_env (unbox ongu) o kn_fresh on_udecl_udecl Xg)).
        destruct Xg as [onI onP onNP onV onNR onPos]; constructor; eauto.
        { (* The block's bodies.  Two induction hypotheses are needed, and the
             general [IH] is kept for that reason: one at the tail environment,
             for the arity, and one at [arities_env], for the constructors.
             The second is available only because that environment is strictly
             smaller than the one declaring the block, which holds because the
             block declares the constructor being looked at.  That is why the
             two walks below keep their [nth_error]s instead of going through
             [Alli_impl] and [All2_impl]. *)
          unshelve eset (IHt := fun p => IH ((Σ', udecl); wfΣ; p) _).
          { constructor. cbn; subst Σ' Σg; lia. }
          clearbody IHt. cbn in IHt.
          apply forall_nth_error_Alli. intros n x hx.
          pose proof (Alli_nth_error _ _ _ _ _ _ onI hx) as Xg.
          (* [ind_type_sort_eq] is the annotated block's extra field: the sort
             an arity records is the one the two folds compute. *)
          refine {| ind_arity_eq := Xg.(ind_arity_eq);
                    ind_type_sort_eq := Xg.(ind_type_sort_eq);
                    ind_cunivs := Xg.(ind_cunivs) |}.
          - apply onArity in Xg. apply Xj; tas.
            apply lift_typing_impl with (1 := Xg); intros ?? HT. split; tas.
            apply (IHt (_; _; _; HT)).
          - pose proof Xg.(onConstructors) as Xg'.
            apply All2_from_nth_error; [now apply All2_length in Xg'|].
            intros nc cdecl cunivs hlt hc hcu.
            pose proof (All2_nth_error _ _ _ Xg' hc hcu) as onc.
            (* The induction hypothesis at [arities_env]: the two [nth_error]s
               are what make that environment smaller. *)
            unshelve eset (IHa := fun p => IH ((arities_env (Σ', udecl) kn m);
                                               wfar; p) _).
            { constructor. cbn. subst Σ' Σg. cbn.
              exact (global_declarations_size_arities _ kn m n x nc cdecl hx hc). }
            clearbody IHa. cbn in IHa.
            destruct onc as [cass tyeq onctyp oncargs oncind].
            unshelve econstructor; eauto.
            { apply Xj; tas.
              apply lift_typing_impl with (1 := onctyp); intros ?? HT. split; tas.
              apply (IHa (_; _; _; HT)). }
            { apply sorts_local_ctx_impl with (1 := oncargs); intros Γ' j Hj. apply Xj; tas.
              apply lift_typing_impl with (1 := Hj); intros ?? HT. split; tas.
              apply (IHa (_; _; _; HT)). }
            { eapply ctx_inst_impl with (1 := oncind); intros ?? Hj. apply Xj; tas.
              apply lift_typing_impl with (1 := Hj); intros ?? Hs. split; tas.
              apply (IHa (_; _; _; Hs)). }
          - pose proof (onProjections Xg); auto.
          - pose proof (ind_sorts Xg) as Xg'. unfold check_ind_sorts in *.
            destruct Xg' as [permissions bounds]. split; [exact permissions|].
            destruct Sort.to_family; auto.
           - apply Xg.(ind_relevance_compat). }
        { apply All_local_env_impl with (1 := onP); intros ?? Hj. apply Xj; tas.
          apply lift_typing_impl with (1 := Hj); intros ?? HT. split; tas.
          apply (IH ((Σ', udecl); (wfΣ; _; _; _; HT))).
          constructor 1. simpl. subst Σ' Σg; cbn; lia. }

  (* Named explicitly rather than by Rocq's automatic naming, which follows
     the number of hypotheses introduced above and so moves whenever a typing
     rule is added or removed. *)
  - assert (X14 : forall Γ t T (Hty : Σ ;;; Γ |- t : T),
                  typing_size Hty < typing_size H ->
                  on_global_env Pj Σ.1 * P Σ Γ t T).
    { intros.
      specialize (IH (Σ; wfΣ; _; _; _; Hty)).
      simpl in IH.
      forward IH.
      constructor 2. simpl. apply H0.
      split; apply IH. }

    assert (Hdecls: typing_size H > 1 -> on_global_env Pj Σ.1).
    { specialize (X14 _ _ _  (type_Type0 _)).
      cbn in X14. intros Hle. apply X14. lia. }

    assert (Hjudg : forall Γ j (Hj : lift_typing typing Σ Γ j),
        lift_typing_size (fun t T H => @typing_size cf gc Σ Γ t T H) _ Hj < typing_size H ->
        Pj Σ Γ j).
    { intros ?? Hj Hlt.
      apply Xj; tas.
      eapply lift_typing_size_impl with (Psize := fun t T H => @typing_size _ _ _ _ t T H) (tu := Hj).
      intros ?? Hty Hlt'; split; tas.
      apply X14 with (Hty := Hty). set (size_mid := lift_typing_size _ _ Hj) in *. lia. }
    clear Xj.

    assert (Hwf : forall Γ' (Hwf : wf_local Σ Γ'),
      All_local_env_size (@typing_size _ _ _) _ Hwf < typing_size H ->
      PΓ Σ Γ').
    { intros. eapply (XΓ _ _ _ Hwf); auto.
    + clear -Pdecl wfΣ X14 H0.
      revert Hwf H0.
      induction Hwf; cbn in *; simpl in *; constructor.
      - simpl in *. apply IHHwf. lia.
      - red. apply (X14 _ _ _ t2.2.π2.1). cbn. lia.
      - simpl in *. apply IHHwf. lia.
      - red. apply (X14 _ _ _ t2.1). cbn. lia.
      - red. apply (X14 _ _ _ t2.2.π2.1). cbn. lia.
    + revert Hwf H0.
      induction Hwf; cbn in *; simpl in *; constructor.
      1,3: apply IHHwf; lia.
      all: eapply Hjudg with (Hj := t2); simpl; cbn.
      all: lia. }

    assert (Htywf : forall Γ' t T (Hty : Σ ;;; Γ' |- t : T),
      typing_size Hty <= typing_size H ->
      PΓ Σ Γ').
    { intros. eapply (Hwf _ (typing_wf_local Hty)); auto.
      pose proof (typing_wf_local_size Hty). lia. }

    clear IH.
    assert (pΓ : PΓ Σ Γ).
    { apply (Htywf _ _ _ H). lia. }
    split; auto.
    set (wfΓ := typing_wf_local H); clearbody wfΓ.

    destruct H; simpl in pΓ;
      try solve [  match reverse goal with
                      H : _ |- _ => eapply H
                    end; eauto;
                    unshelve eapply X14; simpl; auto with arith].

    all: try solve [ match reverse goal with H : _ |- _ => eapply H end;
      eauto; [ unshelve eapply Hjudg | unshelve eapply X14 ]; simpl; auto with arith ].

    (* [type_Lambda] has two typing premises, the codomain's sorting and the
       body's, so the two-branch solver above does not fit it. *)
    -- eapply X2; eauto;
         [ unshelve eapply Hjudg; simpl; auto with arith; try lia
         | unshelve eapply X14; simpl; auto with arith; try lia
         | unshelve eapply X14; simpl; auto with arith; try lia ].

    (* [type_LetIn] is the same shape: it sorts the body's type, which the node
       records, beside typing the body. *)
    -- eapply X3; eauto;
         [ unshelve eapply Hjudg; simpl; auto with arith; try lia
         | unshelve eapply X14; simpl; auto with arith; try lia
         | unshelve eapply X14; simpl; auto with arith; try lia ].

    (* [type_App] takes the domain's and the codomain's sortings as premises in
       place of the product's, so the strengthened induction hypothesis, which
       lets the caller crawl under an application, is bounded by the sizes of
       all three. *)
    -- eapply X4 with (HA := l) (HB := H) (Ht := H0); eauto;
         [ unshelve eapply Hjudg; simpl; auto with arith; try lia
         | unshelve eapply X14; simpl; auto with arith; try lia
         | unshelve eapply X14; simpl; auto with arith; try lia
         | intros t' T' Ht' Hle;
           unshelve eapply X14; simpl; auto with arith; try lia
         | unshelve eapply X14; simpl; auto with arith; try lia ].

    -- match reverse goal with
        H : _ |- _ => eapply H
        end; eauto.
        simpl in Hdecls. apply Hdecls; lia.

    (* [type_Ind] and [type_Construct] now carry a walk over the node's
       arguments, which gets the induction hypothesis exactly as [ind_inst]
       does in [type_Case] below. *)
    -- match goal with ci : ctx_inst _ _ _ _ |- _ =>
         refine (X6 Σ wfΣ Γ wfΓ _ _ _ _ _ _ _ _ _
                   (ctx_inst_Prop_conj ci _)); eauto;
         [ apply Hdecls; simpl; lia
         | intros Γ' t' T' Hty Hle; eapply (X14 _ _ _ Hty); simpl;
           change (fun _ _ _ _ H => typing_size H) with (@typing_size cf gc); lia ]
       end.

    -- match goal with ci : ctx_inst _ _ _ _ |- _ =>
         refine (X7 Σ wfΣ Γ wfΓ _ _ _ _ _ _ _ _ _ _ _
                   (ctx_inst_Prop_conj ci _)); eauto;
         [ apply Hdecls; simpl; lia
         | intros Γ' t' T' Hty Hle; eapply (X14 _ _ _ Hty); simpl;
           change (fun _ _ _ _ H => typing_size H) with (@typing_size cf gc); lia ]
       end.

    -- simpl in pΓ. destruct c0, c1.
       pose proof (wf_pctx' := wf_local_of_wf_local_c wf_pctx).
       eapply (X8 Σ wfΣ Γ (typing_wf_local H0) ci); eauto.
        ++ eapply (X14 _ _ _ H); eauto. rw /predctx; simpl; lia.
        ++ eapply (X14 _ _ _ H); eauto. rw /predctx; simpl; lia.
        ++ eapply (Hwf _ (All_local_env_of_c wf_pctx)).
          rw All_local_env_size_of_c /predctx; simpl.
          change (fun Γ t T (Hty : Σ ;;; Γ |- t : T) => typing_size Hty) with (@typing_size cf gc Σ).
          lia.
        ++ refine (ctx_inst_Prop_conj ind_inst _).
          intros Γ' t' T' Hty Hle. eapply (X14 _ _ _ Hty). simpl.
          change (fun _ _ _ _ H => typing_size H) with (@typing_size cf gc).
          lia.

        ++ eapply (X14 _ _ _ H0); simpl. lia.
        ++ clear Hdecls. simpl in Hwf, Htywf, X14.
          clear -Hwf Htywf X14.
          subst ptm predctx; induction brs_ty.
          ** constructor.
          ** destruct r0 as [eq [wfcbc [t t0]]]. constructor.
              --- split; auto. intros brctxty.
                  repeat split.
                  +++ eapply (Hwf _ (All_local_env_of_c wfcbc)); eauto.
                    rw All_local_env_size_of_c. simpl.
                    change (fun _ _ _ _ H => typing_size H) with (@typing_size cf gc).
                    change (fun _ _ _ H => typing_size H) with (@typing_size cf gc Σ).
                    lia.
                  +++ exact t.
                  +++ unshelve eapply (X14 _ _ _ t _); eauto.
                      simpl. lia.
                  +++ simpl; auto with arith.
                  +++ eapply (X14 _ _ _ t0); eauto. simpl; auto with arith.
                      lia.
              --- apply IHbrs_ty; auto. intros. apply (X14 _ _ _ Hty).
                  simpl; lia.
                  intros.
                  eapply (Hwf _ Hwf0). simpl; lia.
                  intros.
                  eapply (Htywf _ _ _ Hty). simpl; lia.
        ++ unshelve eapply X14; simpl; eauto; lia.

    (* [type_Proj] now walks the node's parameters, as [type_Ind] and
       [type_Construct] walk their arguments, so that walk gets the induction
       hypothesis the same way. *)
    -- match goal with ci : ctx_inst _ _ _ _ |- _ =>
         pose proof (ciP := ctx_inst_Prop_conj (P := P) ci
           (fun Γ' t' T' Hty Hle =>
              ltac:(eapply (X14 _ _ _ Hty); simpl;
                    change (fun _ _ _ _ H => typing_size H) with (@typing_size cf gc);
                    lia)))
       end.
       eapply X9; eauto. apply Hdecls; simpl.
        pose proof (typing_size_pos H). lia.
        eapply (X14 _ _ _  H). simpl. lia.
        eapply (X14 _ _ _  H0). simpl. lia.

    -- clear X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X11 X12 X13 XUp XRaise XLower XUpA.
        eapply X10; eauto; clear X10. simpl in *.
        * assert(forall Γ0 (t T : term) (Hty : Σ;;; Γ0 |- t : T),
                  typing_size Hty <
                  S (All_def_body_c_size (@typing_size _ _ Σ) _ _ _ a1) ->
                  PΓ Σ Γ0).
          {intros. eapply (Htywf _ _ _ Hty); eauto. lia. }
          destruct mfix. now rw nth_error_nil in e.
          depelim a1.
          match goal with t : _ ;;; _ |- dbody _ : _ |- _ => eapply (X _ _ _ t) end.
          simpl. lia.
        * assert(forall j Hj,
                    lift_typing_size (fun t T H => @typing_size _ _ Σ Γ t T H) j Hj <
                    S (All_def_type_c_size (@typing_size _ _ Σ) _ _ a0) ->
                    Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl. change (typing Σ Γ) with (fun t T => typing Σ Γ t T). lia. }
          clear -a0 X.
          revert X. rewrite <- All_def_type_size_of_c.
          generalize (All_def_type_of_c a0). clear a0. intros a0 X.
          induction a0; constructor.
          ++ eapply X with (Hj := p). cbn.
            unfold on_def_type_sorting_size, lift_sorting_size, option_default_size in *.
            cbn in *. lia.
          ++ apply IHa0. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.
        * simpl in X14.
          assert (forall Γ, wf_local Σ Γ ->
                  forall j Hj,
                  lift_typing_size (fun t T H => @typing_size _ _ Σ Γ t T H) j Hj <
                  S (All_def_body_c_size (fun Γ t T H => @typing_size cf gc Σ Γ t T H) _ _ _ a1) ->
                  Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl.
            change (@typing_size cf gc Σ) with (fun Γ t T tu => @typing_size cf gc Σ Γ t T tu) at 5.
            change (@typing cf gc Σ Γ0) with (fun t T => @typing cf gc Σ Γ0 t T) at 1.
            lia. }
          clear -a1 X.
          revert X. rewrite <- All_def_body_size_of_c.
          generalize (All_def_body_of_c a1). clear a1. intros a1 X.
          remember (fix_context mfix) as mfixcontext eqn:e. clear e.
          induction a1; constructor.
          ++ eapply X with (Hj := p). 1: eapply typing_wf_local, p.1. cbn. lia.
          ++ apply IHa1. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.
        * assert (forall Γ0 (t T : term) (Hty : Σ;;; Γ0 |- t : T),
                  typing_size Hty <
                  S (all_size _ (fun x p => Nat.max (@typing_size _ _ Σ _ _ _ p.1)
                                              (@typing_size _ _ Σ _ _ _ p.2)) a2) ->
                  P Σ Γ0 t T).
          { intros. eapply (X14 _ _ _ Hty). simpl. lia. }
          clear -a2 X.
          induction a2; constructor.
          ++ split; [eapply X with (Hty := p.1)|eapply X with (Hty := p.2)]; cbn; lia.
          ++ apply IHa2. intros. eapply X with (Hty := Hty). cbn. lia.

    -- clear X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X12 X13 XUp XRaise XLower XUpA.
        eapply X11; eauto; clear X11. simpl in *.
        * assert(forall Γ0 (t T : term) (Hty : Σ;;; Γ0 |- t : T),
                  typing_size Hty <
                  S (All_def_body_c_size (@typing_size _ _ Σ) _ _ _ a1) ->
                  PΓ Σ Γ0).
          {intros. eapply (Htywf _ _ _ Hty); eauto. lia. }
          destruct mfix. now rw nth_error_nil in e.
          depelim a1.
          match goal with t : _ ;;; _ |- dbody _ : _ |- _ => eapply (X _ _ _ t) end.
          simpl. lia.
        * assert(forall j Hj,
                    lift_typing_size (fun t T H => @typing_size _ _ Σ Γ t T H) j Hj <
                    S (All_def_type_c_size (@typing_size _ _ Σ) _ _ a0) ->
                    Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl. change (typing Σ Γ) with (fun t T => typing Σ Γ t T). lia. }
          clear -a0 X.
          revert X. rewrite <- All_def_type_size_of_c.
          generalize (All_def_type_of_c a0). clear a0. intros a0 X.
          induction a0; constructor.
          ++ eapply X with (Hj := p). cbn.
            unfold on_def_type_sorting_size, lift_sorting_size, option_default_size in *.
            cbn in *. lia.
          ++ apply IHa0. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.
        * simpl in X14.
          assert (forall Γ, wf_local Σ Γ ->
                  forall j Hj,
                  lift_typing_size (fun t T H => @typing_size _ _ Σ Γ t T H) j Hj <
                  S (All_def_body_c_size (fun Γ t T H => @typing_size cf gc Σ Γ t T H) _ _ _ a1) ->
                  Pj Σ Γ j).
          { intros. eapply Hjudg with (Hj := Hj); eauto. simpl.
            change (typing Σ Γ0) with (fun t T => typing Σ Γ0 t T) at 1.
            change (@typing_size cf gc Σ) with (fun Γ t T tu => @typing_size cf gc Σ Γ t T tu) at 5.
            lia. }
          clear -a1 X.
          revert X. rewrite <- All_def_body_size_of_c.
          generalize (All_def_body_of_c a1). clear a1. intros a1 X.
          remember (fix_context mfix) as mfixcontext eqn:e. clear e.
          induction a1; constructor.
          ++ eapply X with (Hj := p). 1: eapply typing_wf_local, p.1. cbn. lia.
          ++ apply IHa1. intros. eapply X with (Hj := Hj); eauto.
            simpl. lia.

    (* [type_Prim]: the components of an array are typing premises, and the
       hypothesis asks for them under [P]. *)
    -- clear X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X13 XUp XRaise XLower XUpA.
       eapply X12; eauto; clear X12. simpl in X14.
       match goal with h : primitive_typing_hyps _ _ _ _ |- _ => generalize dependent h end.
       intros h X14; destruct h as [i|f|s|arr wfl hty hdef hvals]; cbn in X14; constructor; auto.
       * unshelve eapply X14; eauto. simpl. lia.
       * unshelve eapply X14; eauto. simpl. lia.
       * assert (Xv : forall t T (Hty : Σ ;;; Γ |- t : T),
                   typing_size Hty < S (all_size _ (fun x p => typing_size p) hvals) ->
                   P Σ Γ t T).
         { intros t T Hty H. unshelve eapply X14; eauto. simpl.
           match goal with |- _ < S (Nat.max _ (Nat.max _ (Nat.max _ ?b))) =>
             match type of H with _ < S ?a => change a with b in H end end.
           lia. }
         clear -hvals Xv. induction hvals as [|x xs px pxs IH]; constructor.
         ++ apply (Xv _ _ px). cbn. lia.
         ++ apply IH. intros t T Hty H. apply (Xv _ _ Hty). cbn. lia.

    (* [type_Up], [type_Raise] and [type_Lower]. *)
    -- eapply XUp; eauto; unshelve eapply X14; simpl; eauto; lia.
    -- eapply XRaise; eauto; unshelve eapply X14; simpl; eauto; lia.
    -- eapply XLower; eauto; unshelve eapply X14; simpl; eauto; lia.
    -- eapply XUpA; eauto; unshelve eapply X14; simpl; eauto; lia.
    -- eapply XNat; eauto. apply Hdecls. cbn;lia.
    -- eapply XStr; eauto; unshelve eapply X14; simpl; eauto; lia.
Qed.

Lemma typing_ind_env `{cf : checker_flags} {gc : GuardChecker} :
  forall (P : global_env_ext -> context -> term -> term -> Type)
         (Pj : global_env_ext -> context -> judgment -> Type)
         (Pdecl := fun Σ Γ wfΓ t T tyT => P Σ Γ t T)
         (PΓ : global_env_ext -> context -> Type),

    (forall Σ (wfΣ : wf Σ) (Γ : context) (* (wfΓ : wf_local Σ Γ) *) j,
         lift_typing_conj (typing Σ) (P Σ) Γ j -> Pj Σ Γ j) ->

    (forall Σ (wfΣ : wf Σ.1)  (Γ : context) (wfΓ : wf_local Σ Γ),
         All_local_env_over (typing Σ) (Pdecl Σ) Γ wfΓ -> All_local_env (Pj Σ) Γ -> PΓ Σ Γ) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (n : nat) decl,
        nth_error Γ n = Some decl ->
        PΓ Σ Γ ->
        P Σ Γ (tRel n) (lift0 (S n) decl.(decl_type))) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (u : sort),
        PΓ Σ Γ ->
        wf_sort Σ u ->
        P Σ Γ (tSort u) (tSort (Sort.super u))) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (na : aname) (t b : term) (s1 s2 : sort),
        PΓ Σ Γ ->
        lift_typing typing Σ Γ (j_vass_s na t s1) ->
        Pj Σ Γ (j_vass_s na t s1) ->
        Σ ⨾ Γ,, vass na s1 t ⊢ b : tSort s2 ->
        P Σ (Γ,, vass na s1 t) b (tSort s2) ->
        P Σ Γ (tProd na s1 s2 t b) (tSort (Sort.sort_of_product s1 s2))) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (na : aname)
            (t b bty : term) (s1 s2 : sort),
        PΓ Σ Γ ->
        lift_typing typing Σ Γ (j_vass_s na t s1) ->
        Pj Σ Γ (j_vass_s na t s1) ->
        Σ ⨾ Γ,, vass na s1 t ⊢ bty : tSort s2 ->
        P Σ (Γ,, vass na s1 t) bty (tSort s2) ->
        Σ ⨾ Γ,, vass na s1 t ⊢ b : bty ->
        P Σ (Γ,, vass na s1 t) b bty ->
        P Σ Γ (tLambda na s1 s2 t bty b) (tProd na s1 s2 t bty)) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (na : aname)
            (b b_ty b' b'_ty : term) (s s' : sort),
        PΓ Σ Γ ->
        lift_typing typing Σ Γ
          (Judge (Some b) b_ty (Some s) (Some na.(binder_relevance))) ->
        Pj Σ Γ (Judge (Some b) b_ty (Some s) (Some na.(binder_relevance))) ->
        Σ ⨾ Γ,, vdef na s b b_ty ⊢ b'_ty : tSort s' ->
        P Σ (Γ,, vdef na s b b_ty) b'_ty (tSort s') ->
        Σ ⨾ Γ,, vdef na s b b_ty ⊢ b' : b'_ty ->
        P Σ (Γ,, vdef na s b b_ty) b' b'_ty ->
        P Σ Γ (tLetIn na s b b_ty b' b'_ty) (b'_ty {0 := b})) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t : term)
            na A B sA sB u,
        PΓ Σ Γ ->
        lift_typing typing Σ Γ (j_vass_s na A sA) -> Pj Σ Γ (j_vass_s na A sA) ->
        Σ ⨾ Γ ,, vass na sA A ⊢ B : tSort sB ->
        P Σ (Γ ,, vass na sA A) B (tSort sB) ->
        Σ ⨾ Γ ⊢ t : tProd na sA sB A B -> P Σ Γ t (tProd na sA sB A B) ->
        Σ ⨾ Γ ⊢ u : A -> P Σ Γ u A ->
        P Σ Γ (tApp na sA sB A B t u) (B{0 := u})) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) cst u (decl : constant_body),
        on_global_env Pj Σ.1 ->
        PΓ Σ Γ ->
        declared_constant Σ.1 cst decl ->
        consistent_instance_ext Σ decl.(cst_universes) u ->
        P Σ Γ (tConst cst u) (cst_type decl)@[u]) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (ind : inductive) u args
          mdecl idecl (isdecl : declared_inductive Σ.1 ind mdecl idecl),
        on_global_env Pj Σ.1 ->
        PΓ Σ Γ ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        ctx_inst (Prop_conj typing P Σ) Γ args
          (List.rev (ind_telescope mdecl idecl u)) ->
        P Σ Γ (tInd ind u args) (tSort (idecl.(ind_sort)@[u]))) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (ind : inductive) (i : nat) u args
            mdecl idecl cdecl (isdecl : declared_constructor Σ.1 (ind, i) mdecl idecl cdecl),
        on_global_env Pj Σ.1 ->
        PΓ Σ Γ ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        ctx_inst (Prop_conj typing P Σ) Γ args
          (List.rev (cstr_telescope ind mdecl cdecl u)) ->
        P Σ Γ (tConstruct ind i u args) (cstr_node_type ind mdecl cdecl u args)) ->

    (forall (Σ : global_env_ext) (wfΣ : wf Σ) (Γ : context) (wfΓ : wf_local Σ Γ),
    forall (ci : case_info) p c brs indices ps mdecl idecl
      (isdecl : declared_inductive Σ.1 ci.(ci_ind) mdecl idecl),
      on_global_env Pj Σ.1 ->
      PΓ Σ Γ ->
      mdecl.(ind_npars) = ci.(ci_npar) ->
      eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) mdecl idecl) ->
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      wf_predicate mdecl idecl p ->
      consistent_instance_ext Σ (ind_universes mdecl) p.(puinst) ->
      wf_local Σ (Γ ,,, predctx) ->
      forall pret : Σ ⨾ Γ ,,, predctx ⊢ p.(preturn) : tSort ps,
      P Σ (Γ ,,, predctx) p.(preturn) (tSort ps) ->
      PΓ Σ (Γ ,,, predctx) ->
      is_allowed_ind_elimination idecl.(ind_kelim) ps ->
      isSortRel ps ci.(ci_relevance) ->
      ctx_inst (Prop_conj typing P Σ) Γ (p.(pparams) ++ indices)
        (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
      Σ ⨾ Γ ⊢ c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
      P Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)) ->
      isCoFinite mdecl.(ind_finite) = false ->
      let ptm := case_motive predctx p in
      wf_branches idecl brs ->
      All2i (fun i cdecl br =>
        (eq_context_upto_names br.(bcontext) (cstr_branch_context ci mdecl cdecl)) ×
        let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl in
        (PΓ Σ (Γ ,,, brctxty.1) ×
          Prop_conj typing P Σ (Γ ,,, brctxty.1) br.(bbody) brctxty.2 ×
          Prop_conj typing P Σ (Γ ,,, brctxty.1) brctxty.2 (tSort ps))) 0 idecl.(ind_ctors) brs ->
      eta_record idecl = false ->
      p.(pindices) = indices ->
      p.(psort) = ps ->
      Σ ⨾ Γ ⊢ case_type predctx p indices c : tSort ps ->
      P Σ Γ (case_type predctx p indices c) (tSort ps) ->
      P Σ Γ (tCase ci p c brs) (case_type predctx p indices c)) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (p : projection) (c : term) u
          mdecl idecl cdecl pdecl (isdecl : declared_projection Σ.1 p mdecl idecl cdecl pdecl) args s,
        on_global_env Pj Σ.1 -> PΓ Σ Γ ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        Σ ⨾ Γ ⊢ c : tInd p.(proj_ind) u args ->
        P Σ Γ c (tInd p.(proj_ind) u args) ->
        #|args| = ind_npars mdecl ->
        ctx_inst (Prop_conj typing P Σ) Γ args
          (List.rev (ind_params mdecl : context)@[u]) ->
        Σ ⨾ Γ ⊢ subst0 (c :: List.rev args)
                     pdecl.(proj_type)@[u] : tSort s ->
        P Σ Γ (subst0 (c :: List.rev args)
                 pdecl.(proj_type)@[u]) (tSort s) ->
        eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
       P Σ Γ (tProj p u args s c)
              (subst0 (c :: List.rev args)
                 pdecl.(proj_type)@[u])) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (mfix : mfixpoint) (n : nat) decl,
        let types := fix_context mfix in
        fix_guard Σ Γ mfix ->
        nth_error mfix n = Some decl ->
        PΓ Σ (Γ ,,, types) ->
        All (on_def_type (lift_typing typing Σ) Γ) mfix ->
        All (on_def_type (Pj Σ) Γ) mfix ->
        All (on_def_body (lift_typing typing Σ) types Γ) mfix ->
        All (on_def_body (Pj Σ) types Γ) mfix ->
        wf_fixpoint Σ mfix ->
        All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix) ->
        All (on_obligation (P Σ) Γ) (guard_obligations Σ mfix) ->
        P Σ Γ (tFix mfix n) decl.(dtype)) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (mfix : mfixpoint) (n : nat) decl,
        let types := fix_context mfix in
        cofix_guard Σ Γ mfix ->
        nth_error mfix n = Some decl ->
        PΓ Σ (Γ ,,, types) ->
        All (on_def_type (lift_typing typing Σ) Γ) mfix ->
        All (on_def_type (Pj Σ) Γ) mfix ->
        All (on_def_body (lift_typing typing Σ) types Γ) mfix ->
        All (on_def_body (Pj Σ) types Γ) mfix ->
        wf_cofixpoint Σ mfix ->
        P Σ Γ (tCoFix mfix n) decl.(dtype)) ->


    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) p prim_ty cdecl,
       PΓ Σ Γ ->
       primitive_constant Σ (prim_val_tag p) = Some prim_ty ->
       declared_constant Σ prim_ty cdecl ->
       primitive_invariants (prim_val_tag p) cdecl ->
       primitive_typing_hyps typing Σ Γ p ->
       primitive_typing_hyps P Σ Γ p ->
       P Σ Γ (tPrim p) (prim_type p prim_ty)) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t A B : term) s,
        PΓ Σ Γ ->
        Σ ⨾ Γ ⊢ t : A ->
        P Σ Γ t A ->
        Σ ⨾ Γ ⊢ B : tSort s ->
        P Σ Γ B (tSort s) ->
        Σ ⨾ Γ ⊢ A ≡ B : tSort s ->
        P Σ Γ t B) ->

   (* type_Up, type_Raise, type_Lower *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (A : term) (s s' : sort),
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ A : tSort s ->
       P Σ Γ A (tSort s) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       P Σ Γ (tUp s s' A) (tSort s')) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t A : term) (s s' : sort),
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ t : A ->
       P Σ Γ t A ->
       Σ ⨾ Γ ⊢ A : tSort s ->
       P Σ Γ A (tSort s) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       P Σ Γ t (tUp s s' A)) ->

   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) (t A : term) (s s' : sort),
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ t : tUp s s' A ->
       P Σ Γ t (tUp s s' A) ->
       Σ ⨾ Γ ⊢ A : tSort s ->
       P Σ Γ A (tSort s) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       P Σ Γ t A) ->

   (* type_UpA *)
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) na sA sB A B s s' sT sU f,
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ f : tProd na sA sB A B ->
       P Σ Γ f (tProd na sA sB A B) ->
       Σ ⨾ Γ ⊢ tProd na sA sB A B : tSort sT ->
       P Σ Γ (tProd na sA sB A B) (tSort sT) ->
       arity_concl B = Some s ->
       arity_relevant (tProd na sA sB A B) ->
       wf_sort Σ s' ->
       leq_sort (global_ext_constraints Σ) s s' ->
       Σ ⨾ Γ ⊢ arity_up (tProd na sA sB A B) s' : tSort sU ->
       P Σ Γ (arity_up (tProd na sA sB A B)  s') (tSort sU) ->
       P Σ Γ (tUpA (tProd na sA sB A B) s' f) (arity_up (tProd na sA sB A B) s')) ->

    (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ)
       key value md (view : literal_nat_rule_view key md),
       on_global_env Pj Σ.1 -> PΓ Σ Γ ->
       lookup_env Σ.1 key = Some (InductiveDecl md) ->
       P Σ Γ (tNat (mkInd key 0) value) (tInd (mkInd key 0) [] [])) ->
   (forall Σ (wfΣ : wf Σ.1) (Γ : context) (wfΓ : wf_local Σ Γ) n p e,
       PΓ Σ Γ ->
       Σ ⨾ Γ ⊢ e : string_type n -> P Σ Γ e (string_type n) ->
       string_registered Σ.1 n -> string_shape n p e ->
       P Σ Γ (tStr n p e) (string_type n)) ->

       env_prop P Pj PΓ.
Proof.
  intros P Pj Pdecl PΓ; unfold env_prop.
  intros Xj XΓ X X0 X1 X2 X3 X4 X5 X6 X7 X8 X9 X10 X11 X12 X13 XUp XRaise XLower XUpA XNat XStr Σ wfΣ Γ t T H.
  apply typing_ind_env_app_size; eauto.
Qed.

(** A binder at a lifted domain is well sorted at the target sort; used by the
    transports of [conv_up_dom]. *)
Lemma lift_typing_vass_up {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ} {na : aname} {A s1 s1'} :
  lift_typing typing Σ Γ (j_vass_s na A s1) -> wf_sort Σ s1' ->
  leq_sort (global_ext_constraints Σ) s1 s1' ->
  lift_typing typing Σ Γ (j_vass_s na (tUp s1 s1' A) s1').
Proof.
  intros (_ & s & hA & b) w l. destruct b as [[e r]]. cbn in e, r; subst s.
  split; [exact tt|]. exists s1'. split; [eapply type_Up; eassumption|].
  constructor. split; [reflexivity|]. cbn. rw -(leq_relevance_eq l). exact r.
Qed.

End AbstractPositivity.

Ltac my_rename_hyp h th :=
  match th with
  | (wf ?E) => fresh "wf" E
  | (wf (fst_ctx ?E)) => fresh "wf" E
  | (wf _) => fresh "wf"
  | consistent_instance_ext _ _ ?cu => fresh "cu" cu
  | (typing _ _ ?t _) => fresh "type" t
  | (@convSpec _ _ _ _ ?t _) => fresh "conv_relation" t
  | (@convSpec _ _ _ ?t _) => fresh "conv" t
  | (All_local_env (lift_sorting (@typing _ _) _ _) ?G) => fresh "wf" G
  | (All_local_env (lift_sorting (@typing _ _) _) _) => fresh "wf"
  | (All_local_env _ _ ?G) => fresh "H" G
  | context [typing _ _ (_ ?t) _] => fresh "IH" t
  end.

Ltac rename_hyp h ht ::= my_rename_hyp h ht.


#[global]
Hint Mode wf + + + + : typeclass_instances.
#[global]
Hint Mode wf_ext + + + + : typeclass_instances.
#[global]
Hint Resolve wf_ext_wf : core.
#[global]
Hint Resolve wf_ext_consistent : core.
#[global] Hint Immediate wf_local_app_l : wf.
#[global]
Hint Extern 4 (wf_local _ ?Γ) =>
  match goal with
  | [ H : typing _ _ _ _ |- _ ] => exact (typing_wf_local H)
  | [ H : PCUICTypingDef.typing _ _ _ _ _ |- _ ] => exact (typing_wf_local H)
  | [ H : lift_typing0 (typing _ _) _ |- _ ] => exact (lift_typing_wf_local H)
  | [ H : PCUICEnvTyping.lift_typing (typing _ _) _ |- _ ] => exact (lift_typing_wf_local H)
  end : pcuic.
#[global]
Hint Resolve typing_wf_local : wf.
#[global]
Hint Resolve lift_typing_wf_local : wf.

(** A typed arity lift records a syntactic arity (TO_REVIEW note 88): only
    [type_UpA] introduces the node, and the conversion and lift rules keep
    the term. *)
Lemma typing_tUpA_arity `{checker_flags} {gc : GuardChecker} {Σ Γ T s' f X} :
  Σ ⨾ Γ ⊢ tUpA T s' f : X -> {s | arity_concl T = Some s}.
Proof.
  intros d. remember (tUpA T s' f) as t eqn:e.
  induction d; try discriminate; eauto.
  injection e; intros; subst. cbn. eauto.
Qed.
