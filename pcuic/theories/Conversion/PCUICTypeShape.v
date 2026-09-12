(* Distributed under the terms of the MIT license. *)
(** * Two statements about PCUIC TYPING that Conversion/PCUICAlgoConvType.v assumes.

    Both are hypotheses of the section of Conversion/PCUICAlgoConvType.v that
    proves (O4), and neither mentions the algorithmic conversion relation:

      [hConstr : forall Γ i k u args S,
         Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False]

      [hRelUniq : forall Γ A s s',
         Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
         isSortRel s Irrelevant -> isSortRel s' Irrelevant]

    Neither is proved here.  What is proved is the part of each that is pure
    bookkeeping over the typing derivation, so that what is left is a
    statement about [cumulSpec0] alone, in the same vocabulary as sections 7
    and 8 of Conversion/PCUICSortRelevance.v.

    ** 1. A constructor spine is not a type

    Only three typing rules can conclude at a subject of the form
    [mkApps (tConstruct i k u) args]: [type_Construct] (with [args = []]),
    [type_App] (peeling the last argument off the spine) and [type_Cumul].
    Section 2 below reads that off the derivation once and for all: it defines
    [ctor_spine_type Σ Γ], the smallest family of terms containing every
    [type_of_constructor mdecl cdecl (ind,i) u] of a declared constructor and
    closed under the two moves those two remaining rules make (instantiating a
    product, and one [Cumul] step at a sort index), and proves

      [typing_ctor_spine_type : Σ ;;; Γ |- mkApps (tConstruct i k u) args : T ->
                                ctor_spine_type Σ Γ T]

    unconditionally.  The residue is then the single hypothesis

      [ctor_spine_type Σ Γ (tSort S) -> False],

    which mentions no typing derivation of a constructor spine any more, only
    constructor declarations and the conversion relation.

    Section 3 goes one step further and identifies what that residue is about.
    [type_of_constructor] is proved, from [on_declared_constructor] and
    nothing else, to have the shape [it_mkProd_or_LetIn Δ (mkApps (tInd i u) l)]
    ([ind_arity]), and that shape is proved to be neither a sort nor damaged by
    instantiating a head [tProd].  What it is NOT is stable under [cumulSpec0],
    since [cumul_beta] read backwards puts a beta redex on the other side, so
    the invariant has to be [ind_arity] up to a conversion chain
    ([ind_arity_upto], over the [Chain] of Conversion/PCUICSortRelevance.v).
    The residue then splits into the two statements that the chain changes
    neither answer, [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv],
    whose empty-chain instances are the two proved above.  The second is a form
    of injectivity of [tProd], which is where section 8 of
    Conversion/PCUICSortRelevance.v already places [sort_not_irrelevant].

    ** 2. Uniqueness of the relevance of the sort a term inhabits

    This one does not reduce as far.  Written out, it says that two typing
    derivations of the same subject [A] cannot disagree on whether the sort
    they give it is [Sort.sProp].  Two ingredients are isolated in section 4:

    - [sort_types_join], principality for sort types, up to the meta-level
      conversion chains of Conversion/PCUICSortRelevance.v: two sorts of the
      same subject have a common chain ancestor.  This is the part the
      [type_Cumul] chains alone do not give, and it is proved here only for
      the subjects whose typing rule determines its own conclusion type,
      [tSort] and [tRel].
    - [chain_sorts_unique], which is [chain_sorts_statement] of
      Conversion/PCUICSortRelevance.v with the source of the chain allowed to
      be an arbitrary term rather than a sort.  It is a strengthening of an
      already isolated hypothesis, not a new one:
      [chain_sorts_unique_statement] below derives [chain_sorts_statement],
      hence [no_sort_at_sProp], from it.

    Nothing here is admitted and this file declares no axiom. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICWeakeningEnv PCUICWeakeningEnvTyp PCUICSortRelevance
     PCUICValidityCtor
     PCUICOpenStatements.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * 1. Reading a spine off an application                                   *)
(*                                                                            *)
(*  The only syntax needed to case on a derivation whose subject is           *)
(*  [mkApps (tConstruct i k u) args]: such a term is either the head itself   *)
(*  (when [args] is empty) or an application, so every typing rule whose      *)
(*  subject is neither a constructor nor an application is excluded outright. *)
(* ========================================================================== *)

Lemma mkApps_tConstruct_eq_tApp {i k u args t a} :
  mkApps (tConstruct i k u) args = tApp t a ->
  ∑ args', (args = args' ++ [a]) × (t = mkApps (tConstruct i k u) args').
Proof.
  induction args using rev_ind.
  - cbn. intros e. discriminate e.
  - intros e. rewrite mkApps_app in e. cbn in e. noconf e.
    exists args. split; reflexivity.
Qed.

(** Every rule but [type_Construct], [type_App] and [type_Cumul] falls to
    this: its subject is a former that is neither an application nor a
    constructor, and [mkApps_nisApp] forces the spine to be empty. *)
Ltac ctor_clash :=
  match goal with
  | e : _ = mkApps (tConstruct _ _ _) _ |- _ =>
      exfalso;
      let e' := fresh in
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]; discriminate e'
  end.

(* ========================================================================== *)
(** * 2. The types a constructor spine can have                               *)
(* ========================================================================== *)

(** The closure of the constructor types under the two moves the typing rules
    make on the way up a spine.  [ct_app] is [type_App]: the spine's type was
    a product and one more argument is applied.  [ct_conv] is [type_Cumul].
    Note that [ct_app] does not ask for [a] to be typed, and [ct_conv] does not
    ask for the target to be typed either: dropping those premises only makes
    the family larger, hence the hypothesis about it stronger, and neither is
    of any use in refuting [tSort]. *)
Inductive ctor_spine_type {cf} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| ct_decl ind i u mdecl idecl cdecl :
    declared_constructor Σ (ind, i) mdecl idecl cdecl ->
    (* the declared type's own typing, which [type_Construct] has and
       [validity_Construct] reads off it under no hypothesis at all.  Carried
       for the reason [ct_app] carries the argument's: every construction of
       this family has it, and carrying it is what lets the ZETA steps of a
       telescope be built downstream, by [cumul_zeta], instead of assumed
       through the reduction half of Property 1.  Section 125 of TO_REVIEW.md. *)
    (∑ Ty, Σ ;;; Γ |- type_of_constructor mdecl cdecl (ind, i) u : Ty) ->
    ctor_spine_type Σ Γ (type_of_constructor mdecl cdecl (ind, i) u)
(** The argument's TYPING is carried, and the product's sort with it.  Both
    are in scope at every [type_App] step of [typing_ctor_spine_type] below,
    so carrying them costs nothing there and makes this family SMALLER, which
    makes every residue stated over it weaker.  Dropping them is what made
    [ind_arity_upto_tProd_inv] quantify over an arbitrary [a], and that is
    what separated it from [PCUICIndSpine.telescope_chain_app], which is the
    same fact with these premises. *)
| ct_app na A B a s :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ctor_spine_type Σ Γ (tProd na A B) -> ctor_spine_type Σ Γ (B {0 := a})
| ct_conv A B s :
    ctor_spine_type Σ Γ A ->
    @cumulSpec0 _ typing Σ Γ Cumul A B (tSort s) ->
    ctor_spine_type Σ Γ B.
Arguments ct_conv {cf Σ Γ} [A B s].

(** The whole of the typing side of [hConstr], in one induction.  Eleven of the
    fourteen rules are refuted by [ctor_clash]; the three that survive are
    exactly the three constructors of [ctor_spine_type]. *)
Lemma typing_ctor_spine_type {cf} {Σ : global_env_ext} {wfΣ : wf Σ} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall i k u args, t = mkApps (tConstruct i k u) args -> ctor_spine_type Σ Γ T.
Proof.
  induction H; intros i0 k0 u0 sp Heq; try ctor_clash.
  - (* type_App: the spine loses its last argument, and [ct_app] puts it back *)
    destruct (mkApps_tConstruct_eq_tApp (eq_sym Heq)) as [sp' [_ e]].
    eapply ct_app; [eassumption|eassumption|].
    exact (IHtyping2 wfΣ i0 k0 u0 sp' e).
  - (* type_Construct: the base case, with the declared type's typing read off
       [validity_Construct], which needs nothing beyond [wf Σ] *)
    eapply ct_decl; [eassumption|].
    destruct (validity_Construct (wfΣ := wfΣ) a d c) as (_ & s0 & hs0 & _).
    exists (tSort s0). exact hs0.
  - (* type_Cumul *)
    exact (ct_conv (IHtyping1 wfΣ i0 k0 u0 sp Heq) c).
Qed.

(** So [hConstr] is this, and nothing else. *)
Definition no_ctor_spine_type_at_sort {cf} (Σ : global_env_ext) : Type :=
  forall (Γ : context) (S : sort), ctor_spine_type Σ Γ (tSort S) -> False.

Theorem no_constructor_at_sort_from {cf} {Σ : global_env_ext} {wfΣ : wf Σ} :
  no_ctor_spine_type_at_sort Σ ->
  forall (Γ : context) i k u args S,
    Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False.
Proof.
  intros h Γ i k u args S H.
  exact (h Γ S (typing_ctor_spine_type H i k u args eq_refl)).
Qed.

(* ========================================================================== *)
(** * 3. What the residue is about: telescopes over an inductive spine        *)
(* ========================================================================== *)

(** The shape [on_constructor.cstr_eq] gives a constructor's type: the
    parameters and the arguments, then the inductive applied to something. *)
Definition ind_arity (T : term) : Type :=
  ∑ (Δ : context) (ind : inductive) (u : Instance.t) (l : list term),
    T = it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l).

Lemma ind_arity_intro {Δ f l ind u} :
  f = tInd ind u -> ind_arity (it_mkProd_or_LetIn Δ (mkApps f l)).
Proof. intros ->. now exists Δ, ind, u, l. Qed.

Lemma ind_arity_not_tSort {T s} : ind_arity T -> T = tSort s -> False.
Proof.
  intros [Δ [ind [u [l ->]]]]. revert s.
  induction Δ as [|d Δ IH] using rev_ind; intros s.
  - cbn. intros h. apply mkApps_eq_sort in h as [_ h]. discriminate h.
  - rewrite it_mkProd_or_LetIn_app. destruct d as [nd [bd|] td]; cbn; discriminate.
Qed.

(** [it_mkProd_or_LetIn] folds the OUTERMOST binder last, so a head [tProd]
    comes from the LAST entry of the telescope; the rest of the telescope is
    the codomain, and substituting into it keeps the shape.  This is the one
    step of the [type_App] case that is purely syntactic. *)
Lemma ind_arity_tProd_inv {na A B} :
  ind_arity (tProd na A B) -> forall a, ind_arity (B {0 := a}).
Proof.
  intros [Δ [ind [u [l e]]]] a.
  destruct Δ as [|d Δ _] using rev_ind.
  - exfalso. cbn in e.
    destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]. discriminate e'.
  - rewrite it_mkProd_or_LetIn_app in e. destruct d as [nd [bd|] td]; cbn in e.
    + discriminate e.
    + noconf e.
      exists (subst_context [a] 0 Δ), ind, u, (map (subst [a] #|Δ|) l).
      unfold subst1.
      rewrite subst_it_mkProd_or_LetIn subst_mkApps Nat.add_0_r. reflexivity.
Qed.

(** The head of a constructor's conclusion, once [type_of_constructor] has
    performed the [inds] substitution, is the inductive itself.  Upstream this
    is [PCUICInductives.subst_inds_concl_head]; that file is not on this
    branch, so it is reproved here. *)
Lemma nth_error_inds {mind u bodies n} :
  n < #|bodies| ->
  nth_error (inds mind u bodies) n = Some (tInd (mkInd mind (#|bodies| - S n)) u).
Proof.
  unfold inds.
  induction #|bodies| in n |- *.
  - intros h. exfalso. inversion h.
  - intros h. destruct n as [|n]; cbn.
    + now rewrite ?Nat.sub_0_r.
    + apply IHn0. cbn in h. lia.
Qed.

Lemma subst_inds_head {mind ui bodies i k n} :
  i < #|bodies| -> n = #|bodies| - S i + k ->
  subst (inds mind ui bodies) k (tRel n) = tInd (mkInd mind i) ui.
Proof.
  intros hi ->.
  assert (hnth : nth_error (inds mind ui bodies) (#|bodies| - S i)
                 = Some (tInd (mkInd mind i) ui)).
  { rewrite (@nth_error_inds mind ui bodies (#|bodies| - S i) ltac:(lia)).
    replace (#|bodies| - S (#|bodies| - S i)) with i by lia. reflexivity. }
  assert (harith : #|bodies| - S i + k = k + (#|bodies| - S i)) by lia.
  rewrite (subst_rel_eq _ k _ _ _ hnth harith). reflexivity.
Qed.

Section ConstructorShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** So a declared constructor's type is a telescope over an inductive spine.
    Only [cstr_eq] of [on_constructor] is used: no metatheory beyond the
    well-formedness of the environment. *)
Lemma ind_arity_type_of_constructor {ind i u mdecl idecl cdecl} :
  declared_constructor Σ (ind, i) mdecl idecl cdecl ->
  ind_arity (type_of_constructor mdecl cdecl (ind, i) u).
Proof using wfΣ.
  intros declc.
  assert (hi : inductive_ind ind < #|ind_bodies mdecl|).
  { destruct declc as [[_ hnth] _]. now apply nth_error_Some_length in hnth. }
  destruct (on_declared_constructor declc) as [_ [cunivs [_ onc]]].
  destruct ind as [mind idx]. cbn in hi, onc |- *.
  unfold type_of_constructor. cbn.
  rewrite onc.(cstr_eq) -it_mkProd_or_LetIn_app.
  rewrite subst_instance_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn.
  unfold cstr_concl, cstr_concl_head.
  rewrite subst_instance_mkApps subst_mkApps.
  eapply ind_arity_intro.
  apply (subst_inds_head (i := idx)); [exact hi|len; lia].
Qed.

(** The invariant that carries up the closure of section 2 cannot be
    [ind_arity] itself: [ct_conv] takes a type to anything [Cumul]-related to
    it, and [cumul_beta] read backwards through [cumul_Sym] puts a beta redex
    there, which is not syntactically a telescope over an inductive spine.
    (This is the same observation as section 4 of
    Conversion/PCUICSortRelevance.v, in a different place.)  So the invariant
    has to be [ind_arity] up to conversion, and the chains of that file are
    exactly the right closure: they compose at unrelated type indices, which
    is what [ct_conv] needs. *)
Definition ind_arity_upto (Γ : context) (T : term) : Type :=
  ∑ (Δ : context) (ind : inductive) (u : Instance.t) (l : list term),
    (∑ Ty, Σ ;;; Γ |- it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l) : Ty)
    × Chain Σ Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)) T.

Lemma ind_arity_upto_intro {Γ T} :
  (∑ Ty, Σ ;;; Γ |- T : Ty) -> ind_arity T -> ind_arity_upto Γ T.
Proof.
  intros hT [Δ [ind [u [l ->]]]]. exists Δ, ind, u, l.
  split; [exact hT|apply chain_nil].
Qed.

(** With that, the residue of section 2 comes down to two no-confusion facts
    about the conversion relation.  Both are the statement that a chain out of
    a telescope over an inductive spine cannot change the answer to a question
    that is already settled syntactically: their empty-chain instances are
    [ind_arity_not_tSort] and [ind_arity_tProd_inv], proved above.  The second
    is a form of injectivity of [tProd], which is where section 8 of
    Conversion/PCUICSortRelevance.v already puts [sort_not_irrelevant].
    Neither is proved here. *)
Definition ind_arity_upto_not_sort : Type :=
  forall (Γ : context) (S : sort), ind_arity_upto Γ (tSort S) -> False.

(** With [ct_app] carrying the argument's typing, so does this: the [a] is no
    longer arbitrary.  That is what makes it the same statement as
    [PCUICIndSpine.telescope_chain_app] restricted to an inductive codomain,
    rather than a strictly stronger one. *)
Definition ind_arity_upto_tProd_inv : Type :=
  forall (Γ : context) na A B a s,
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ind_arity_upto Γ (tProd na A B) -> ind_arity_upto Γ (B {0 := a}).

Theorem no_ctor_spine_type_at_sort_from :
  ind_arity_upto_not_sort -> ind_arity_upto_tProd_inv ->
  no_ctor_spine_type_at_sort Σ.
Proof using wfΣ.
  intros hns hprod Γ S h.
  (* [ind_arity_upto] is the invariant; only [ct_decl] and [ct_conv] are
     discharged here, and [ct_conv] is one [chain_snoc]. *)
  assert (hinv : forall Γ' T, ctor_spine_type Σ Γ' T -> ind_arity_upto Γ' T).
  { intros Γ' T c.
    induction c as [ind i u mdecl idecl cdecl declc hTy
                   |na A B a s hprodty ha c IH|A B s c IH hc].
    - exact (ind_arity_upto_intro hTy (ind_arity_type_of_constructor declc)).
    - exact (hprod Γ' na A B a s hprodty ha IH).
    - destruct IH as [Δ [ind [u [l [hTel ch]]]]].
      exists Δ, ind, u, l. split; [exact hTel|].
      eapply chain_snoc; [exact ch|]. exists (tSort s). exact hc. }
  exact (hns Γ S (hinv Γ (tSort S) h)).
Qed.

End ConstructorShape.

(* ========================================================================== *)
(** * 4. Uniqueness of the relevance of the sort of a term                    *)
(* ========================================================================== *)

(** [chain_sorts_statement] of Conversion/PCUICSortRelevance.v, with the
    source of the two chains an arbitrary term instead of a sort.  It is a
    strengthening of that statement and not an independent one: taking [X] to
    be a sort and the first chain empty gives it back, see
    [chain_sorts_unique_statement]. *)
Definition chain_sorts_unique {cf} (Σ : global_env_ext) : Type :=
  forall (Γ : context) (X : term) (s s' : sort),
    Chain Σ Γ X (tSort s) -> Chain Σ Γ X (tSort s') ->
    relevance_of_sort s = relevance_of_sort s'.

Lemma chain_sorts_unique_statement {cf} {Σ : global_env_ext} :
  chain_sorts_unique Σ -> chain_sorts_statement Σ.
Proof.
  intros h Γ a b ch. exact (h Γ (tSort a) a b (chain_nil Σ Γ (tSort a)) ch).
Qed.

(** Principality, for sort types, up to chains: this is what a plain induction
    on the two derivations does not give, because the two derivations of the
    same subject may end in the same rule and still make different choices in
    its premises.  [type_Cumul] itself is harmless, and [sort_typing_chain] of
    Conversion/PCUICSortRelevance.v already absorbs it; the two lemmas below
    prove the statement for the two subjects whose rule leaves no choice at
    all. *)
Definition sort_types_join {cf} (Σ : global_env_ext) : Type :=
  forall (Γ : context) (A : term) (s s' : sort),
    Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
    ∑ T0, Chain Σ Γ T0 (tSort s) × Chain Σ Γ T0 (tSort s').

Lemma sort_types_join_tSort {cf} {Σ : global_env_ext} {Γ a s s'} :
  Σ ;;; Γ |- tSort a : tSort s -> Σ ;;; Γ |- tSort a : tSort s' ->
  ∑ T0, Chain Σ Γ T0 (tSort s) × Chain Σ Γ T0 (tSort s').
Proof.
  intros h h'. exists (tSort (Sort.super a)).
  exact (sort_typing_chain h a eq_refl, sort_typing_chain h' a eq_refl).
Qed.

(** The same three-line induction as [sort_typing_chain], for [tRel]: the
    context entry, not the derivation, fixes the type. *)
Lemma rel_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall n decl, t = tRel n -> nth_error Γ n = Some decl ->
  Chain Σ Γ (lift0 (S n) decl.(decl_type)) T.
Proof.
  induction H; intros n0 decl0 Ea Hnth; try discriminate.
  - (* type_Rel: the context entry is the same one, so the chain is empty *)
    noconf Ea.
    assert (edecl : Some decl0 = Some decl).
    { rewrite -Hnth. eassumption. }
    noconf edecl. apply chain_nil.
  - (* type_Cumul *)
    eapply chain_snoc; [exact (IHtyping1 n0 decl0 Ea Hnth)|].
    exists (tSort s). exact c.
Qed.

(** A typeable [tRel] does point at an entry: same induction again. *)
Lemma typing_tRel_nth_error {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall n, t = tRel n -> ∑ decl, nth_error Γ n = Some decl.
Proof.
  induction H; intros n0 Ea; try discriminate.
  - noconf Ea. eexists. eassumption.
  - now eapply IHtyping1.
Qed.

Lemma sort_types_join_tRel {cf} {Σ : global_env_ext} {Γ n s s'} :
  Σ ;;; Γ |- tRel n : tSort s -> Σ ;;; Γ |- tRel n : tSort s' ->
  ∑ T0, Chain Σ Γ T0 (tSort s) × Chain Σ Γ T0 (tSort s').
Proof.
  intros h h'.
  destruct (typing_tRel_nth_error h n eq_refl) as [decl hnth].
  exists (lift0 (S n) decl.(decl_type)).
  exact (rel_typing_chain h n decl eq_refl hnth,
         rel_typing_chain h' n decl eq_refl hnth).
Qed.

(** [hRelUniq], from the two. *)
Theorem sort_relevance_unique_from {cf} {Σ : global_env_ext} :
  sort_types_join Σ -> chain_sorts_unique Σ -> @RelSortUniqueStatement cf Σ.
Proof.
  intros hjoin huniq Γ A s s' h h' hr.
  destruct (hjoin Γ A s s' h h') as [T0 [ch ch']].
  rewrite -(huniq Γ T0 s s' ch ch'). exact hr.
Qed.

(* ========================================================================== *)
(** * 4bis. A bare cofixpoint is not a type either                            *)
(*                                                                            *)
(*  The cofixpoint counterpart of section 2, and it is strictly easier: a      *)
(*  bare [tCoFix] is not an application, so [type_App] cannot produce one and  *)
(*  the only rules left are [type_CoFix] and [type_Cumul].  So there is no     *)
(*  product instantiation to invert, and the whole of the residue is the       *)
(*  [ind_arity] shape of the cofixpoint's own type, which [wf_cofixpoint]      *)
(*  pins syntactically.                                                       *)
(*                                                                            *)
(*  This is what discharges [hCoFixTy] of Conversion/PCUICAlgoConvType.v,      *)
(*  which [cd_CoFix] creates; PCUICRecordEta.v does the last step, since the   *)
(*  closure the two typing rules generate is its [arity_reach].               *)
(* ========================================================================== *)

Section CoFixShape.

(** [decompose_prod_assum] loses nothing: the telescope it peels off and the
    body it stops at rebuild the term it was given. *)
Lemma decompose_prod_assum_spec {Γ t ctx ty} :
  decompose_prod_assum Γ t = (ctx, ty) ->
  it_mkProd_or_LetIn ctx ty = it_mkProd_or_LetIn Γ t.
Proof.
  induction t in Γ, ctx, ty |- *; cbn; try (intros [= <- <-]; reflexivity).
  - intro h. exact (IHt2 _ _ _ h).
  - intro h. exact (IHt3 _ _ _ h).
Qed.

(** [check_one_cofix] succeeds exactly when the definition's type is a
    telescope over an applied inductive, which is [ind_arity]. *)
Lemma check_one_cofix_ind_arity {d ind} :
  check_one_cofix d = Some ind -> ind_arity d.(dtype).
Proof.
  destruct d as [na ty bod arg]; cbn.
  destruct (decompose_prod_assum [] ty) as [ctx ty'] eqn:e1.
  destruct (decompose_app ty') as [hd args] eqn:e2.
  destruct hd; cbn; try discriminate.
  intros _.
  assert (e : ty = it_mkProd_or_LetIn ctx (mkApps (tInd ind0 ui) args)).
  { rewrite -(decompose_app_inv e2). exact (eq_sym (decompose_prod_assum_spec e1)). }
  rewrite e. exact (ind_arity_intro eq_refl).
Qed.

(** Every entry of a well formed cofixpoint passes [check_one_cofix]. *)
Lemma map_option_out_map_nth {A B} {f : A -> option B} {l l' i x} :
  map_option_out (map f l) = Some l' -> nth_error l i = Some x ->
  ∑ y, f x = Some y.
Proof.
  induction l in l', i |- *; cbn.
  - intros _ h. rewrite nth_error_nil in h. discriminate h.
  - destruct (f a) as [b|] eqn:ea; [|discriminate].
    destruct (map_option_out (map f l)) as [l0|] eqn:el; [|discriminate].
    intros _ h. destruct i as [|i]; cbn in h.
    + noconf h. exists b. exact ea.
    + exact (IHl l0 i eq_refl h).
Qed.

Lemma wf_cofixpoint_ind_arity {Σ : global_env} {mfix idx decl} :
  wf_cofixpoint Σ mfix -> nth_error mfix idx = Some decl ->
  ind_arity decl.(dtype).
Proof.
  intros hwf hnth.
  unfold wf_cofixpoint, wf_cofixpoint_gen in hwf.
  destruct (map_option_out (map check_one_cofix mfix)) as [l|] eqn:e;
    [|discriminate hwf].
  destruct (map_option_out_map_nth e hnth) as [ind hind].
  exact (check_one_cofix_ind_arity hind).
Qed.

(** The closure of the cofixpoint types under the two moves the typing rules
    make on a bare [tCoFix].  There are only two: [type_CoFix] itself and
    [type_Cumul].  Compare [ctor_spine_type] of section 2, which needs a third
    for [type_App]; a bare cofixpoint is not an application, so that rule
    cannot conclude at one. *)
Inductive cofix_type {cf} (Σ : global_env_ext) (Γ : context) : term -> Type :=
| cft_decl mfix idx decl :
    nth_error mfix idx = Some decl ->
    wf_cofixpoint Σ mfix ->
    (* as at [ct_decl]: [type_CoFix]'s [All (on_def_type ...) mfix] gives this
       at the [nth_error] index, so carrying it costs nothing *)
    (∑ Ty, Σ ;;; Γ |- decl.(dtype) : Ty) ->
    cofix_type Σ Γ decl.(dtype)
| cft_conv A B s :
    cofix_type Σ Γ A ->
    @cumulSpec0 _ typing Σ Γ Cumul A B (tSort s) ->
    cofix_type Σ Γ B.
Arguments cft_decl {cf Σ Γ} [mfix idx decl].
Arguments cft_conv {cf Σ Γ} [A B s].

(** The whole of the typing side, in one induction.  Every rule but
    [type_CoFix] and [type_Cumul] has a subject that is not a [tCoFix]. *)
Lemma typing_cofix_type {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall mfix idx, t = tCoFix mfix idx -> cofix_type Σ Γ T.
Proof.
  induction H; intros mfix0 idx0 Heq; try discriminate Heq.
  - (* type_CoFix, the base case: the definition's own type is typed by the
       [All (on_def_type ...)] premise at the [nth_error] index *)
    noconf Heq. eapply cft_decl; [eassumption|eassumption|].
    pose proof (nth_error_all e a0) as hd.
    destruct hd as (_ & s0 & hs0 & _). exists (tSort s0). exact hs0.
  - (* type_Cumul *)
    exact (cft_conv (IHtyping1 mfix0 idx0 Heq) c).
Qed.

End CoFixShape.

(* ========================================================================== *)
(** * 5. What is left                                                         *)
(*                                                                            *)
(*  [no_constructor_at_sort_from] and [sort_relevance_unique_from] have        *)
(*  exactly the types of [hConstr] and [hRelUniq] of                          *)
(*  Conversion/PCUICAlgoConvType.v, so plugging them in replaces those two     *)
(*  hypotheses by, respectively,                                              *)
(*                                                                            *)
(*   - [no_ctor_spine_type_at_sort], or the pair                              *)
(*     [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv] that implies   *)
(*     it, both no-confusion statements about [cumulSpec0] chains;            *)
(*   - [sort_types_join] and [chain_sorts_unique], the second of which also    *)
(*     discharges [hSort], the third hypothesis of that section, through       *)
(*     [chain_sorts_unique_statement] and                                      *)
(*     [PCUICSortRelevance.sort_not_irrelevant_from_chain].                    *)
(*                                                                            *)
(*  Nothing in the list is a statement about the algorithmic conversion        *)
(*  relation, and nothing in it is new: each is an instance of the confluence  *)
(*  and injectivity facts that section 8 of Conversion/PCUICSortRelevance.v    *)
(*  already identifies as this branch's missing layer.                        *)
(* ========================================================================== *)
