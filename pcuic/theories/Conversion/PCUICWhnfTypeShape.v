(* Distributed under the terms of the MIT license. *)
(** * The four shapes of a weak head normal TYPE

    [WhnfTypeShapeStatement] of Conversion/PCUICAlgoConvComplete.v: a weak head
    normal form that is typed at a sort is a sort, a product, an applied
    inductive, or a neutral.  It is one of the two inputs to
    [neutral_at_any_type], through which six cases of (O8) pass, and it says
    nothing about conversion: it is inversion of typing at a sort.

    [whnf] has eight rules.  Four of them give the four shapes the conclusion
    offers, so the whole content is that the other four are not types:

    - [whnf_tLambda], a lambda,
    - [whnf_tConstruct], a constructor spine,
    - [whnf_tCoFix], a cofixpoint spine,
    - [whnf_tPrim], a primitive.

    The constructor spine is already done: [no_ctor_spine_type_at_sort] of
    Conversion/PCUICTypeShape.v is exactly it, and that file reduces it to two
    statements about inductive arities.  The PRIMITIVE is proved outright
    below, and for a reason particular to this branch: [type_Prim] is
    commented out in PCUICTyping.v, so a primitive has no typing rule at all
    and therefore no type at all.  The remaining two are parked here, each
    stated at the term whose typing is to be refuted, so that the subject is
    quantified in the PREMISE and not in the conclusion alone.

    All three are true for the same reason and none of them is about
    conversion.  A lambda's type is a product up to a conversion chain, a
    cofixpoint's is the declared [dtype] up to one, a primitive's is the
    primitive's own type up to one; in each case reaching a sort means a chain
    from a non-sort to a sort, which is the vocabulary of sections 7 and 8 of
    Conversion/PCUICSortRelevance.v and of the [ind_arity_upto] argument of
    Conversion/PCUICTypeShape.v.  Reconstructing them is the same work as
    [no_ctor_spine_type_at_sort_from], once per head, and that work is
    started here: each of the two is SPLIT the way
    Conversion/PCUICTypeShape.v splits the constructor one, into a TYPING
    half and a CONVERSION half.  The typing halves, [typing_lam_type] and
    [typing_cofix_spine_type], are proved.  What is left,
    [no_prod_chain_to_sort] and [no_cofix_chain_to_sort], mentions no
    typing rule at all: each says that no chain of [Cumul] steps takes the
    head's own type to a sort.

    The COFIXPOINT half then costs nothing new.  `wf_cofixpoint_ind_arity` of
    Conversion/PCUICTypeShape.v reads the [ind_arity] shape of a cofixpoint's
    declared type off [check_one_cofix], which is the exact analogue at the
    other head of [ind_arity_type_of_constructor], so
    [no_cofix_chain_to_sort_from] below mirrors
    [no_ctor_spine_type_at_sort_from] line for line and rests on the same two
    hypotheses that file already parks for the constructor,
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv].  So the only
    residue this file adds is the LAMBDA one. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICSN PCUICNormal
     PCUICAlgoConv PCUICSortRelevance PCUICTypeShape PCUICRecordEta
     PCUICOpenStatementsCore PCUICOpenStatements
     PCUICInduction.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The typing half of the lambda residue

    Conversion/PCUICTypeShape.v splits [no_ctor_spine_type_at_sort] into a
    TYPING part, one induction over the typing derivation collecting what the
    type of a constructor spine can be, and a CONVERSION part, the refutation
    of the resulting chain.  The same split applies to the lambda, and the
    typing part is proved here.  What is left is then purely about conversion
    chains, which is where it belongs.

    Stated outside the section, with [Σ] explicit, because the constructors of
    [typing] quantify over the environment, so an induction on a typing
    derivation generalises it and a motive mentioning a FIXED section variable
    cannot be formed.  This is why Conversion/PCUICTypeShape.v states
    [ctor_spine_type] the same way. *)

(** The type of a lambda: a product, followed by any number of [type_Cumul]
    steps.  Only two of the typing rules survive the equation. *)
Inductive lam_type {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> Type :=
| lt_prod na A B : lam_type Σ Γ (tProd na A B)
| lt_conv A B s :
    lam_type Σ Γ A -> Σ ;;; Γ ⊢ A ≤S[Cumul] B : tSort s -> lam_type Σ Γ B.

Lemma typing_lam_type {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall na A b, t = tLambda na A b -> lam_type Σ Γ T.
Proof.
  induction H; intros na0 A0 b0 elam; try discriminate elam.
  - apply lt_prod.
  - exact (lt_conv _ _ _ _ _ (IHtyping1 na0 A0 b0 elam) c).
Qed.

(** ** The typing half of the cofixpoint residue

    The same split, at the other head.  A cofixpoint spine is either the
    cofixpoint itself or an application, so every typing rule whose subject is
    neither is excluded outright, and three survive: [type_CoFix],
    [type_App] and [type_Cumul].  This mirrors [ctor_spine_type] of
    Conversion/PCUICTypeShape.v rule for rule. *)

Lemma mkApps_tCoFix_eq_tApp {mfix idx args t a} :
  mkApps (tCoFix mfix idx) args = tApp t a ->
  ∑ args', (args = args' ++ [a]) × (t = mkApps (tCoFix mfix idx) args').
Proof.
  induction args using rev_ind.
  - cbn. intros e. discriminate e.
  - intros e. rewrite mkApps_app in e. cbn in e. noconf e.
    exists args. split; reflexivity.
Qed.

Ltac cofix_clash :=
  match goal with
  | e : _ = mkApps (tCoFix _ _) _ |- _ =>
      exfalso;
      let e' := fresh in
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]; discriminate e'
  end.

(** As with [ctor_spine_type], [cs_app] does not ask for the argument to be
    typed and [cs_conv] does not ask for the target to be typed: dropping
    those premises only makes the family larger, hence the hypothesis about it
    stronger, and neither is of any use in refuting [tSort]. *)
Inductive cofix_spine_type {cf : checker_flags} (Σ : global_env_ext)
  (Γ : context) : term -> Type :=
| cs_decl mfix idx decl :
    nth_error mfix idx = Some decl -> wf_cofixpoint Σ mfix ->
    (* as at [ct_decl] and [cft_decl] of Conversion/PCUICTypeShape.v:
       [type_CoFix]'s [All (on_def_type ...) mfix] gives this at the
       [nth_error] index, and downstream it is what lets the telescope's zeta
       steps be built rather than assumed.  Section 125 of TO_REVIEW.md. *)
    (∑ Ty, Σ ;;; Γ |- decl.(dtype) : Ty) ->
    cofix_spine_type Σ Γ decl.(dtype)
(** Same as [ctor_spine_type]'s [ct_app]: the argument's typing and the
    product's sort travel with the step. *)
| cs_app na A B a s :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    cofix_spine_type Σ Γ (tProd na A B) -> cofix_spine_type Σ Γ (B {0 := a})
| cs_conv A B s :
    cofix_spine_type Σ Γ A ->
    Σ ;;; Γ ⊢ A ≤S[Cumul] B : tSort s ->
    cofix_spine_type Σ Γ B.

Lemma typing_cofix_spine_type {cf : checker_flags} {Σ : global_env_ext}
  {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall mfix idx args, t = mkApps (tCoFix mfix idx) args ->
  cofix_spine_type Σ Γ T.
Proof.
  induction H; intros mfix0 idx0 sp ecofix; try cofix_clash.
  - (* type_App: the spine loses its last argument, and [cs_app] puts it back *)
    destruct (mkApps_tCoFix_eq_tApp (eq_sym ecofix)) as [sp' [_ e]].
    eapply cs_app; [eassumption|eassumption|].
    exact (IHtyping2 mfix0 idx0 sp' e).
  - (* type_CoFix: the base case *)
    destruct sp as [|x sp _] using rev_ind;
      [cbn in ecofix; noconf ecofix; eapply cs_decl;
       [eassumption|eassumption
       |pose proof (nth_error_all e a0) as hd;
        destruct hd as (_ & s0 & hs0 & _); exists (tSort s0); exact hs0]|].
    rewrite mkApps_app in ecofix. cbn in ecofix. discriminate ecofix.
  - (* type_Cumul *)
    exact (cs_conv _ _ _ _ _ (IHtyping1 mfix0 idx0 sp ecofix) c).
Qed.

(** ** The typing half at a SORT, and two statements that are FALSE

    Reflexivity's [cd_Sort] branch needs, from [Σ ;;; Γ |- tSort s0 : A] with
    [A]'s weak head normal form a sort [tSort S], the bound
    [compare_sort Σ Cumul (Sort.super s0) S].  The typing half is the same
    induction as [typing_lam_type]: only [type_Sort] and [type_Cumul] can
    conclude at a sort.

    ** Why the obvious conversion half is FALSE, twice

    It is tempting to state the rest as "a [Cumul] comparison with a sort on
    one side has a sort on the other", in one direction or both.  **Both are
    refutable, and by the same well typed counterexample.**  Take [cumul_beta]
    with its body [t] instantiated to [tSort s0], so that [t {0 := a}] IS
    [tSort s0]:

      [tApp (tLambda na A (tSort s0)) a  ≤s[pb]  tSort s0]

    All three premises are satisfiable, so this is not a vacuous instance. It
    refutes "the right side is a sort implies the left side is", the left being
    an application.  And [cumul_Sym], whose conclusion is at [pb] while its
    premise is at [Conv], turns it round:

      [tSort s0  ≤s[pb]  tApp (tLambda na A (tSort s0)) a]

    which refutes "the left side is a sort implies the right side is".  A sort
    is related to every redex that contracts to it, in both directions, so
    neither one-sided nor two-sided phrasing survives.

    That is why the residue below is stated at the END of the chain and not
    step by step: it says only that WHEN the chain's endpoint is a sort, the
    universes are ordered, which the detour through a redex does not disturb,
    since returning to a sort requires a genuine [cumul_Sort] step and that
    step carries the order.  It is the same species as
    [ind_arity_upto_not_sort] of Conversion/PCUICTypeShape.v and as
    [no_prod_chain_to_sort] above: a no-confusion fact about [Cumul] chains. *)

(** The chain from an arbitrary sort, not from [Sort.super s0].  Stated that
    way because TWO branches of reflexivity need it and they start at different
    sorts: [cd_Sort] at [Sort.super s0], the type [type_Sort] gives a sort, and
    [cd_Prod] at [Sort.sort_of_product s1 s2], the type [type_Prod] gives a
    product.  One residue therefore serves both. *)
Inductive sort_chain {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  (s0 : sort) : term -> Type :=
| sc_base : sort_chain Σ Γ s0 (tSort s0)
| sc_conv A B s :
    sort_chain Σ Γ s0 A -> Σ ;;; Γ ⊢ A ≤S[Cumul] B : tSort s ->
    sort_chain Σ Γ s0 B.

Lemma typing_sort_type {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall s0, t = tSort s0 -> sort_chain Σ Γ (Sort.super s0) T.
Proof.
  induction H; intros ssub esort; try discriminate esort.
  - noconf esort. apply sc_base.
  - eapply sc_conv; [exact (IHtyping1 ssub esort)|eassumption].
Qed.

(** [cd_Sort] also asks for [wf_sort] of the subject's own sort, and the same
    induction yields it: [type_Sort] carries it as a premise and [type_Cumul]
    passes it through.  Stated separately rather than bundled into
    [sort_chain] so that the chain carries only what the chain is about. *)
Lemma typing_sort_wf {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall s0, t = tSort s0 -> wf_sort Σ s0.
Proof.
  induction H; intros ssub esort; try discriminate esort.
  - noconf esort. assumption.
  - exact (IHtyping1 ssub esort).
Qed.

(** ** The typing half at a PRODUCT

    Reflexivity's [cd_Prod] branch needs, from [Σ ;;; Γ |- tProd na A B : tSort S],
    the two sorts of the domain and the codomain WITH their typing premises, and
    the bound [compare_sort Σ Cumul (Sort.sort_of_product s1 s2) S].  Only
    [type_Prod] can introduce a product and only [type_Cumul] can re-index it,
    so the same two case induction applies, and the base of the chain carries
    exactly [type_Prod]'s premises, which are exactly [cd_Prod]'s.  That is the
    mirroring between the two systems paying off: nothing has to be
    reconstructed, only carried. *)
Inductive prod_type {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  (na : aname) (A B : term) : term -> Type :=
| pt_prod s1 s2 :
    lift_typing typing Σ Γ (j_vass_s na A s1) ->
    Σ ;;; Γ ,, vass na A |- B : tSort s2 ->
    prod_type Σ Γ na A B (tSort (Sort.sort_of_product s1 s2))
| pt_conv T U s :
    prod_type Σ Γ na A B T -> Σ ;;; Γ ⊢ T ≤S[Cumul] U : tSort s ->
    prod_type Σ Γ na A B U.

Lemma typing_prod_type {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall na A B, t = tProd na A B -> prod_type Σ Γ na A B T.
Proof.
  induction H; intros na0 A0 B0 eprod; try discriminate eprod.
  - noconf eprod. eapply pt_prod; eassumption.
  - eapply pt_conv; [exact (IHtyping1 na0 A0 B0 eprod)|eassumption].
Qed.

(** The chain, split into the part that is DATA and the part that is a residue:
    the two sorts and their premises come out of the base, and everything after
    the base is a [sort_chain] from [Sort.sort_of_product s1 s2].  So [cd_Prod]
    needs no residue of its own; it needs [sort_chain_leq], which [cd_Sort]
    already needs. *)
Lemma prod_type_chain {cf : checker_flags} {Σ : global_env_ext}
  {Γ na A B T} (H : prod_type Σ Γ na A B T) :
  ∑ s1 s2, lift_typing typing Σ Γ (j_vass_s na A s1)
         × (Σ ;;; Γ ,, vass na A |- B : tSort s2)
         × sort_chain Σ Γ (Sort.sort_of_product s1 s2) T.
Proof.
  induction H as [s1 s2 hA hB|T0 U s h IH hc].
  - exists s1, s2. split; [exact hA|]. split; [exact hB|]. apply sc_base.
  - destruct IH as [s1 [s2 [hA [hB ch]]]].
    exists s1, s2. split; [exact hA|]. split; [exact hB|].
    eapply sc_conv; [exact ch|exact hc].
Qed.

(** ** The three heads whose rule concludes at the DECLARATION's own type

    [cn_Const], [cn_Fix] and [cn_CoFix] conclude at [cst_type@[u]] and at
    [decl.(dtype)], which is exactly where [type_Const], [type_Fix] and
    [type_CoFix] conclude.  So reflexivity at these heads needs the BASE of the
    chain and nothing about its endpoint: no residue, unlike [cd_Sort] and
    [cd_Prod], whose rules conclude at an arbitrary [tSort S] under a bound.

    Each is the same two case induction as [typing_prod_type]: only the
    head's own rule can introduce it and only [type_Cumul] can re-index it,
    and here the [type_Cumul] case simply passes the base through. *)

Lemma typing_const_base {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall c u, t = tConst c u ->
  ∑ decl, wf_local Σ Γ × declared_constant Σ c decl
        × consistent_instance_ext Σ decl.(cst_universes) u.
Proof.
  induction H; intros cst0 ui0 econst; try discriminate econst.
  - noconf econst. exists decl. split; [assumption|]. split; assumption.
  - exact (IHtyping1 cst0 ui0 econst).
Qed.

Lemma typing_fix_base {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall mfix n, t = tFix mfix n ->
  ∑ decl, wf_local Σ Γ × fix_guard Σ Γ mfix × (nth_error mfix n = Some decl)
        × All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
        × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix
        × wf_fixpoint Σ mfix.
Proof.
  induction H; intros mfix0 n0 efix; try discriminate efix.
  - noconf efix. exists decl.
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; assumption.
  - exact (IHtyping1 mfix0 n0 efix).
Qed.

Lemma typing_cofix_base {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall mfix n, t = tCoFix mfix n ->
  ∑ decl, wf_local Σ Γ × cofix_guard Σ Γ mfix × (nth_error mfix n = Some decl)
        × All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix
        × All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix
        × wf_cofixpoint Σ mfix.
Proof.
  induction H; intros mfix0 n0 ecofix; try discriminate ecofix.
  - noconf ecofix. exists decl.
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [assumption|]. split; assumption.
  - exact (IHtyping1 mfix0 n0 ecofix).
Qed.

(* ========================================================================== *)
(** * Property 1 lives in PCUICOpenStatementsCore.v                          *)
(*                                                                            *)
(*  [type_hd_view], [ChainTypeConstructorsInj] and [ChainReductionComplete]    *)
(*  were stated here.  They are open assumptions, so they belong in a          *)
(*  statements file, and they had to move UPSTREAM for a second reason: the     *)
(*  derivation they feed, [PCUICIndSpine.telescope_chain_app_of_inj], has to   *)
(*  sit before PCUICValidityFull.v, which is where the first consumer of       *)
(*  [telescope_chain_app_env] is.  Section 120 of TO_REVIEW.md records the      *)
(*  move.  What is left here is everything PROVED from them.                   *)
(* ========================================================================== *)

Section Shape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A lambda is not a type. *)
Definition no_lambda_at_sort : Type :=
  forall Γ na A t S, Σ ;;; Γ |- tLambda na A t : tSort S -> False.

(** A cofixpoint spine is not a type. *)
Definition no_cofix_spine_at_sort : Type :=
  forall Γ mfix idx args S,
    Σ ;;; Γ |- mkApps (tCoFix mfix idx) args : tSort S -> False.

(** A primitive is not a type. *)
Definition no_prim_at_sort : Type :=
  forall Γ p S, Σ ;;; Γ |- tPrim p : tSort S -> False.

(** The statement is [WhnfTypeShapeStatement] of
    Conversion/PCUICOpenStatements.v. *)

(** [no_prim_at_sort] is PROVED, and for a reason worth stating: [type_Prim]
    is commented out on this branch (see PCUICTyping.v, where the comment
    explains that [cumulSpec0] has no congruence for primitives, so
    [type_Prim] would be the one typing rule with no matching conversion
    rule).  So a primitive has NO typing rule at all, and the only derivation
    that could give it a type is [type_Cumul], which needs one already.  The
    induction therefore closes on every rule.  This is stronger than the
    statement above: a primitive has no type whatsoever. *)
Lemma no_prim_typed {Γ p T} : Σ ;;; Γ |- tPrim p : T -> False.
Proof using wfΣ.
  intro h. remember (tPrim p) as t0 eqn:eprim. revert p eprim.
  induction h; intros p0 eprim; try discriminate eprim.
  exact (IHh1 wfΣ p0 eprim).
Qed.

Lemma no_prim_at_sort_proved : no_prim_at_sort.
Proof using wfΣ. intros Γ p S h. exact (no_prim_typed h). Qed.

(** So the lambda residue is this, and nothing else: no chain of [Cumul] steps
    takes a PRODUCT to a SORT.  Stated over [lam_type] rather than over a bare
    conversion, so that the product it starts from is the one the typing
    derivation produced and not an arbitrary one. *)
Definition no_prod_chain_to_sort : Type :=
  forall Γ S, lam_type Σ Γ (tSort S) -> False.

Theorem no_lambda_at_sort_from : no_prod_chain_to_sort -> no_lambda_at_sort.
Proof using Type.
  intros h Γ na A t S hty.
  exact (h Γ S (typing_lam_type hty na A t eq_refl)).
Qed.

(** And the cofixpoint residue is likewise purely about chains. *)
Definition no_cofix_chain_to_sort : Type :=
  forall Γ S, cofix_spine_type Σ Γ (tSort S) -> False.

(** ** The cofixpoint residue costs nothing new either

    The three constructors of [cofix_spine_type] map one to one onto the three
    of [arity_reach] of PCUICRecordEta.v, exactly as [ctor_spine_type]'s do,
    and the base case goes through [wf_cofixpoint_ind_arity] of
    Conversion/PCUICTypeShape.v where the constructor case goes through
    [ind_arity_type_of_constructor].  So the cofixpoint half of
    [whnf_type_shape] reduces to [arity_reach_not_sort], the SAME single
    residue the constructor half already reduces to, rather than to the pair
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv]. *)
Lemma cofix_spine_type_arity_reach {Γ T} :
  cofix_spine_type Σ Γ T -> @arity_reach cf Σ Γ T.
Proof using wfΣ.
  induction 1 as [mfix idx decl hnth hwf hTy
                 |na A B a s hprodty ha c IH|A B s c IH hc].
  - destruct (wf_cofixpoint_ind_arity hwf hnth) as [Δ [ind [u [l e]]]].
    rewrite e in hTy |- *. exact (ar_arity _ _ _ _ _ hTy).
  - eapply ar_app; [exact hprodty|exact ha|exact IH].
  - eapply ar_step; [exact IH|]. exists s. exact hc.
Qed.

Theorem no_cofix_spine_at_sort_from_reach :
  @arity_reach_not_sort cf Σ -> no_cofix_spine_at_sort.
Proof using wfΣ.
  intros h Γ mfix idx args S hty.
  exact (h Γ S (cofix_spine_type_arity_reach
                  (typing_cofix_spine_type hty mfix idx args eq_refl))).
Qed.

Theorem no_cofix_spine_at_sort_from :
  no_cofix_chain_to_sort -> no_cofix_spine_at_sort.
Proof using Type.
  intros h Γ mfix idx args S hty.
  exact (h Γ S (typing_cofix_spine_type hty mfix idx args eq_refl)).
Qed.

(** And that residue is discharged from the SAME two hypotheses the
    constructor case already uses.  [wf_cofixpoint_ind_arity] of
    Conversion/PCUICTypeShape.v reads the [ind_arity] shape of a cofixpoint's
    declared type off [check_one_cofix], which is the exact analogue of
    [ind_arity_type_of_constructor] at the other head, and the rest of the
    argument is [no_ctor_spine_type_at_sort_from] line for line.  So the
    cofixpoint half of [whnf_type_shape] costs NOTHING new: it rests on
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv], which
    Conversion/PCUICTypeShape.v already parks for the constructor half. *)
Theorem no_cofix_chain_to_sort_from :
  @ind_arity_upto_not_sort cf Σ -> @ind_arity_upto_tProd_inv cf Σ ->
  no_cofix_chain_to_sort.
Proof using wfΣ.
  intros hns hprod Γ S h.
  assert (hinv : forall Γ' T, cofix_spine_type Σ Γ' T -> @ind_arity_upto cf Σ Γ' T).
  { intros Γ' T c.
    induction c as [mfix idx decl hnth hwf hTy
                   |na A B a s hprodty ha c IH|A B s c IH hc].
    - exact (ind_arity_upto_intro hTy (wf_cofixpoint_ind_arity hwf hnth)).
    - exact (hprod Γ' na A B a s hprodty ha IH).
    - destruct IH as [Δ [ind [u [l [hTel ch]]]]].
      exists Δ, ind, u, l. split; [exact hTel|].
      eapply chain_snoc; [exact ch|]. exists (tSort s). exact hc. }
  exact (hns Γ S (hinv Γ (tSort S) h)).
Qed.

Theorem whnf_type_shape
  (hCtor : @no_ctor_spine_type_at_sort cf Σ)
  (hLam : no_lambda_at_sort)
  (hCoFix : no_cofix_spine_at_sort) :
  WhnfTypeShapeStatement Σ.
Proof using wfΣ.
  intros Γ A s w hA.
  destruct w as [t wne|s0|na A0 B0|na A0 t|i univ args|i k u args|mfix idx args|p].
  - right. right. exact wne.
  - left. left. exists s0. reflexivity.
  - left. right. exists na, A0, B0. reflexivity.
  - exfalso. exact (hLam _ _ _ _ _ hA).
  - right. left. exists i, univ, args. reflexivity.
  - exfalso. exact (no_constructor_at_sort_from hCtor _ i k u args _ hA).
  - exfalso. exact (hCoFix _ _ _ _ _ hA).
  - exfalso. exact (no_prim_at_sort_proved _ _ _ hA).
Qed.


(** The form that makes discharging [WhnfTypeShapeStatement] worth doing.

    [whnf_type_shape] above takes three inputs.  Two of them,
    [no_ctor_spine_type_at_sort] and [no_cofix_spine_at_sort], now reduce to
    the SAME single residue, [arity_reach_not_sort], which every consumer of
    this statement already assumes.  So the whole statement costs exactly one
    thing that is not already assumed: the LAMBDA residue. *)
(** The conversion half, and the only thing [cd_Sort] still costs.  See the
    note above for the two phrasings that are refutable and why this one is
    stated at the chain's endpoint instead.

    Consumed by Conversion/PCUICAlgoConvComplete.v as [hSortChain], where
    [refl_at_sort] and [refl_at_prod] discharge reflexivity's [cd_Sort] and
    [cd_Prod] branches from it and from nothing else.  Two branches for one
    residue is the reason it is stated over an arbitrary base sort. *)
Definition sort_chain_leq : Type :=
  forall Γ s0 S,
    sort_chain Σ Γ s0 (tSort S) -> compare_sort Σ Cumul s0 S.

(** A [lam_type] family IS a chain out of some product; the family exists only
    because the product is not known in advance. *)
Lemma lam_type_chain {Γ T} : lam_type Σ Γ T -> ∑ na A B, Chain Σ Γ (tProd na A B) T.
Proof using Type.
  induction 1 as [na A B|A B s c IH hc].
  - exists na, A, B. apply chain_nil.
  - destruct IH as [na [A0 [B0 ch]]]. exists na, A0, B0.
    eapply chain_snoc; [exact ch|]. exists (tSort s). exact hc.
Qed.

(** [no_prod_chain_to_sort] from Property 1: the two endpoints are weak head
    normal, a product and a sort, so the head view lands in its OFF DIAGONAL
    and there is nothing there. *)
Theorem no_prod_chain_to_sort_of_inj :
  ChainTypeConstructorsInj Σ -> no_prod_chain_to_sort.
Proof using wfΣ.
  intros h Γ S lt.
  destruct (lam_type_chain lt) as [na [A [B ch]]].
  destruct (h Γ (tProd na A B) (tSort S) (whnf_tProd _ _ _ _ _) (whnf_tSort _ _ _) ch)
    as [[[(s0 & s0' & e1 & _) | (na' & na'' & A' & A'' & B' & B'' & s1 & s2 & _ & e2 & _)]
        | (i & u & u' & args & args' & e1 & _)] | [_ w']].
  - discriminate e1.
  - discriminate e2.
  - destruct (mkApps_nisApp (eq_sym e1) eq_refl) as [e' _]. discriminate e'.
  - exact (whne_tSort_False w').
Qed.

(** [sort_chain_leq] from the same: both endpoints are sorts, so the head view
    lands in its sort case and hands back the universe comparison. *)
Theorem sort_chain_leq_of_inj :
  ChainTypeConstructorsInj Σ -> sort_chain_leq.
Proof using wfΣ.
  intros h Γ s0 S ch.
  assert (chain : Chain Σ Γ (tSort s0) (tSort S)).
  { clear h. induction ch as [|A B s c IH hc].
    - apply chain_nil.
    - eapply chain_snoc; [exact IH|]. exists (tSort s). exact hc. }
  destruct (h Γ (tSort s0) (tSort S) (whnf_tSort _ _ _) (whnf_tSort _ _ _) chain)
    as [[[(sa & sb & ea & eb & hcmp) | (na & na' & A & A' & B & B' & s1 & s2 & ea & _)]
        | (i & u & u' & args & args' & ea & _)] | [w _]].
  - noconf ea. noconf eb. exact hcmp.
  - discriminate ea.
  - exfalso. destruct (mkApps_nisApp (eq_sym ea) eq_refl) as [e' _]. discriminate e'.
  - exfalso. exact (whne_tSort_False w).
Qed.


Theorem whnf_type_shape_of_reach
  (hReach : @arity_reach_not_sort cf Σ)
  (hLam : no_lambda_at_sort) :
  WhnfTypeShapeStatement Σ.
Proof using wfΣ.
  exact (whnf_type_shape (no_ctor_spine_type_at_sort_from_reach hReach) hLam
           (no_cofix_spine_at_sort_from_reach hReach)).
Qed.

End Shape.

(* ========================================================================== *)
(** * The reduction half, which needs relevance exclusivity                   *)
(*                                                                            *)
(*  [whred] is indexed by [relevance_exclusive], so this half lives in its own *)
(*  section rather than widening [Shape]'s hypotheses and with them the closed *)
(*  types of everything proved there.                                         *)
(* ========================================================================== *)

Section ShapeRed.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hrel : relevance_exclusive Σ}.

(** [telescope_whred_shape] moved to PCUICRecordEta.v, where the SHAPE reading
    of injectivity down a telescope now lives: the earliest consumer of
    [arity_reach_not_sort] is Conversion/PCUICAlgoConvType.v, upstream of this
    file, so the derivation had to go upstream with it.  Section 121 of
    TO_REVIEW.md records the move. *)

End ShapeRed.
