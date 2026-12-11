(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICReflect PCUICContextSubst PCUICUnivSubst PCUICSigmaCalculus.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelFixOk ModelAccess.

(** * Induction on a block with nested arguments: the direct route

    [ModelFixOk.rec_step] gives the induction hypothesis only for the
    arguments of a constructor whose type ends in the block's own inductive
    ([rec_ih]).  An argument whose type is a container applied to the block
    ([list (rose A)]) is read with the container's own least fixed point;
    its interpretation is an accessible reading of the block's tuple
    ([ModelAccess.AccR]), and the hypothesis at such an argument is that [P]
    holds at every occurrence in its canonical support ([AllC]).

    Here the accessibility data of each nested argument is abstract
    ([nest_occ]).  Deriving it from the positivity check, the guard side and
    the entry into [block_ok] are not done here (design note
    [design/R241-direct-route.md]).

    - [rec_ih_nested]/[rec_step_nested]: the nested hypothesis and step.
    - [hrec_nested_of_lfp] (a): for a block whose interpretation is the
      least tuple of an accessible operator that decodes into constructors,
      the nested induction principle holds.
    - [hrec_of_nested] (b): the nested principle implies the [rec_step]
      one, in the form of the [hrec] context of [ModelFixSol]/[ModelFixType]. *)

(** Run 242: the body is the functor [ModelFixNestedF] over [FixOkT], so that it can
    also be [Include]d on top of any module that already contains [ModelFixOk] (the
    [ModelGlobal] chain, see [ModelBlockN]) without entering the main Include chain.
    [ModelFixNested] below is the former module, with the same contents. *)
Module Type FixOkT (Z : IZFU). Include ModelFixOk.ModelFixOk Z. End FixOkT.

Module ModelFixNestedF (Import Z : IZFU) (Import M : FixOkT Z).
Import L.
Set Default Goal Selector "!".

(** The library, instantiated once more: its [fam]/[lfp_fam] unfold to
    the ones of the chain. *)
Module AC := ModelAccess.ModelAccess Z.

(** ** Accessibility data of a nested argument

    For the values [E] of a constructor's arguments, the argument's type
    read as a function of the block's tuple ([na_F E]), with a canonical
    support ([na_B E], occurrence codes [na_g E], bound [na_A]). *)
Record nest_occ (n : nat) : Type := {
  na_F : (nat -> ZFSet) -> (ZFSet -> ZFSet) -> ZFSet;
  na_A : ZFSet;
  na_B : (nat -> ZFSet) -> ZFSet -> ZFSet;
  na_g : (nat -> ZFSet) -> ZFSet -> ZFSet -> ZFSet;
  na_small : na_A ∈ 𝕍 n;
  na_acc : forall E, AC.AccR n (na_F E) na_A (na_B E) (na_g E) }.
Arguments na_F {n}. Arguments na_A {n}. Arguments na_B {n}. Arguments na_g {n}.
Arguments na_small {n}. Arguments na_acc {n}.

(** A nesting annotation of a block: which arguments [q] of the constructor
    [k] of the body [j] are nested, with their data. *)
Definition nest_ann (n : nat) : Type := nat -> nat -> nat -> option (nest_occ n).

(** [P] at the occurrence codes of the family indexing ([AC.fcode]). *)
Definition onCode (P : nat -> list ZFSet -> ZFSet -> SProp) : ZFSet -> ZFSet -> SProp :=
  AC.onCode P.

(** ** The nested hypothesis and step *)
Definition nest_ih {n} (nest : nest_ann n) (j k : nat) (P : nat -> list ZFSet -> ZFSet -> SProp)
    (E : nat -> ZFSet) : SProp :=
  forall q (no : nest_occ n), nest j k q = Some no ->
    AC.AllC (fun _ => na_B no E) (fun _ => na_g no E) (onCode P) ∅ (E q).

Definition rec_ih_nested (g : genv) (kn : kername) (u : Instance.t) (v w : valuation) {n}
    (nest : nest_ann n) (j k : nat) (P : nat -> list ZFSet -> ZFSet -> SProp)
    (cdecl : constructor_body) (E : nat -> ZFSet) : SProp :=
  rec_ih g kn u v w P cdecl E ∧ nest_ih nest j k P E.

Definition rec_step_nested (g : genv) (kn : kername) (mdecl : mutual_inductive_body) (u : Instance.t)
    (v : valuation) {n} (nest : nest_ann n) (P : nat -> list ZFSet -> ZFSet -> SProp) : SProp :=
  forall j idecl k cdecl pv iv bs,
    nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    #|pv| = mdecl.(ind_npars) ->
    tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
    ctor_fits g (subst_instance_valuation u v) mdecl idecl pv iv k bs ->
    rec_ih_nested g kn u v (subst_instance_valuation u v) nest j k P cdecl
      (tenv g (subst_instance_valuation u v) (ctel cdecl) (penv g (subst_instance_valuation u v) mdecl pv) bs) ->
    P j (pv ++ iv) (ctor_val idecl k bs).

(** The nested hypothesis is about occurrences in the tuple: when the
    argument's value is in its reading at [X], every occurrence of its
    support is in [X]. *)
Lemma nest_occ_in {n} (no : nest_occ n) E X x b :
  AC.TSp n X -> x ∈ na_F no E X -> b ∈ na_B no E x ->
  psnd (na_g no E x b) ∈ X (pfst (na_g no E x b)).
Proof.
  intros hX hx hb. exact (sndS (AC.InT_eta X _ (fstS (sndS (na_acc no E X hX x hx)) b hb))).
Qed.

(** The nested part of the coverage asked by [lfp_decodes]: when each
    occurrence of a nested argument's support is an occurrence of the
    operator's support at the constructor's value , the
    hypothesis of the operator gives the nested one. *)
Lemma nest_ih_of_cover {n} (nest : nest_ann n) j k P E
    (B : ZFSet -> ZFSet -> ZFSet) (gs : ZFSet -> ZFSet -> ZFSet -> ZFSet) i x :
  (forall q (no : nest_occ n), nest j k q = Some no -> forall b, b ∈ na_B no E (E q) ->
     exS ZFSet (fun c => c ∈ B i x ∧ gs i x c ≡ na_g no E (E q) b)) ->
  AC.AllC B gs (onCode P) i x -> nest_ih nest j k P E.
Proof.
  intros hcov hall q no hq b hb.
  destruct (hcov q no hq b hb) as [c [hc e]].
  refine (transpS (fun o => onCode P (pfst o) (psnd o)) e _).
  exact (hall c hc).
Qed.

(** ** (b) The nested principle gives the [rec_step] one *)
Lemma rec_step_nested_of g kn mdecl u v {n} (nest : nest_ann n) P :
  rec_step g kn mdecl u v P -> rec_step_nested g kn mdecl u v nest P.
Proof.
  intros h j idecl k cdecl pv iv bs hj hk hpv hp hfit [hih _].
  exact (h j idecl k cdecl pv iv bs hj hk hpv hp hfit hih).
Qed.

Theorem hrec_of_nested g kn mdecl u v {n} (nest : nest_ann n) :
  (forall P, rec_step_nested g kn mdecl u v nest P ->
     forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x) ->
  forall P, rec_step g kn mdecl u v P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x.
Proof. intros h P hs. exact (h P (rec_step_nested_of g kn mdecl u v nest P hs)). Qed.

(** ** (a) A block interpreted as the least tuple of an accessible operator

    [Φ] is an accessible tuple operator ([ModelAccess]), the block's
    interpretation is its least tuple at the codes [AC.fcode j a], and every
    element of [Φ] at a code decodes into a constructor whose arguments fit
    and whose recursive and nested arguments are covered by the canonical
    support (stated for every [P], in continuation form: no existential over
    the syntax). *)
Section Lfp.
Context (g : genv) (kn : kername) (mdecl : mutual_inductive_body) (u : Instance.t) (v : valuation).
Context (n : nat) (nest : nest_ann n).
Context (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (A : ZFSet) (B : ZFSet -> ZFSet -> ZFSet)
  (gs : ZFSet -> ZFSet -> ZFSet -> ZFSet).
Context (hA : A ∈ 𝕍 n) (hmaps : AC.Maps n Φ) (hacc : AC.AccC n Φ A B gs).

Definition block_is_lfp : SProp :=
  forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ↔
    x ∈ AC.T n Φ (AC.fcode j a).

Definition lfp_decodes : SProp :=
  forall j a x, x ∈ Φ (AC.T n Φ) (AC.fcode j a) -> forall Q : SProp,
    (forall idecl k cdecl pv iv bs,
       nth_error mdecl.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
       #|pv| = mdecl.(ind_npars) ->
       tsat g (subst_instance_valuation u v) (ptel mdecl) junk pv ->
       ctor_fits g (subst_instance_valuation u v) mdecl idecl pv iv k bs ->
       a ≡ pv ++ iv -> x ≡ ctor_val idecl k bs ->
       (forall P, AC.AllC B gs (onCode P) (AC.fcode j a) x ->
          rec_ih_nested g kn u v (subst_instance_valuation u v) nest j k P cdecl
            (tenv g (subst_instance_valuation u v) (ctel cdecl)
               (penv g (subst_instance_valuation u v) mdecl pv) bs)) ->
       Q) ->
    Q.

Theorem hrec_nested_of_lfp :
  block_is_lfp -> lfp_decodes ->
  forall P, rec_step_nested g kn mdecl u v nest P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x.
Proof.
  intros hblk hdec P hstep j a x hx.
  apply (fstS (hblk j a x)) in hx. revert j a x hx.
  apply (AC.T_ind_fam n Φ A B gs hA hmaps hacc P).
  intros j a x hx hall. apply (hdec j a x hx).
  intros idecl k cdecl pv iv bs hj hk hpv hp hfit ea ex hcov.
  refine (transpS (fun a => P j a x) (sym ea) _).
  refine (transpS (fun x => P j _ x) (sym ex) _).
  exact (hstep j idecl k cdecl pv iv bs hj hk hpv hp hfit (hcov P hall)).
Qed.

(** Both forms together: the [hrec] of [ModelFixSol]/[ModelFixType]. *)
Corollary hrec_of_lfp :
  block_is_lfp -> lfp_decodes ->
  forall P, rec_step g kn mdecl u v P ->
    forall j a x, x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> P j a x.
Proof.
  intros hblk hdec. exact (hrec_of_nested g kn mdecl u v nest (hrec_nested_of_lfp hblk hdec)).
Qed.
End Lfp.

End ModelFixNestedF.

Module ModelFixNested (Import Z : IZFU).
Include ModelFixOk.ModelFixOk Z.
Include ModelFixNestedF Z.
End ModelFixNested.
