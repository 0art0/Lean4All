(* Distributed under the terms of the MIT license. *)
(** Classify weak-head normal types as sorts, products, applied inductives, or
   neutrals. Typing excludes lambdas, constructor and cofixpoint spines, and
   primitives; chain no-confusion facts provide the nontrivial exclusions.
   Longer notes: [proof-commentary-legacy.md#pcuicwhnftypeshape]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICSN PCUICNormalLegacy
     PCUICAlgoConv PCUICSortRelevance PCUICTypeShape PCUICRecordEta
     PCUICOpenStatements.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** A lambda's type is a product followed by [type_Cumul] steps. Collect that
   typing invariant separately from the conversion-chain fact that excludes a
   sort endpoint. *)
Inductive lam_type {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> Type :=
| lt_prod na A B : lam_type Σ Γ (tProd na A B)
| lt_conv A B s :
    lam_type Σ Γ A -> Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s -> lam_type Σ Γ B.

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
    cofix_spine_type Σ Γ decl.(dtype)
(** Same as [ctor_spine_type]'s [ct_app]: the argument's typing and the
    product's sort travel with the step. *)
| cs_app na A B a s :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    cofix_spine_type Σ Γ (tProd na A B) -> cofix_spine_type Σ Γ (B {0 := a})
| cs_conv A B s :
    cofix_spine_type Σ Γ A ->
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s ->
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
      [cbn in ecofix; noconf ecofix; eapply cs_decl; eassumption|].
    rewrite mkApps_app in ecofix. cbn in ecofix. discriminate ecofix.
  - (* type_Cumul *)
    exact (cs_conv _ _ _ _ _ (IHtyping1 mfix0 idx0 sp ecofix) c).
Qed.

(** Track a sort's type from [Sort.super] through conversion steps. Shape
   conclusions must concern normal endpoints: a non-normal beta redex can
   convert to a sort without being syntactically one. *)
Inductive sort_chain {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  (s0 : sort) : term -> Type :=
| sc_base : sort_chain Σ Γ s0 (tSort s0)
| sc_conv A B s :
    sort_chain Σ Γ s0 A -> Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s ->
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
    the bound [compare_sort Σ Conv (Sort.sort_of_product s1 s2) S].  Only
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
    prod_type Σ Γ na A B T -> Σ ;;; Γ ⊢ T ≤S[Conv] U : tSort s ->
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

(** Primitives have no typing constructor in this presentation. Induction on
   typing therefore excludes them at every type, including through
   [type_Cumul]. *)
Lemma no_prim_typed {Γ p T} : Σ ;;; Γ |- tPrim p : T -> False.
Proof using wfΣ.
  intro h. remember (tPrim p) as t0 eqn:eprim. revert p eprim.
  induction h; intros p0 eprim; try discriminate eprim.
  exact (IHh1 wfΣ p0 eprim).
Qed.

Lemma no_prim_at_sort_proved : no_prim_at_sort.
Proof using wfΣ. intros Γ p S h. exact (no_prim_typed h). Qed.

(** So the lambda residue is this, and nothing else: no chain of [Conv] steps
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
  induction 1 as [mfix idx decl hnth hwf
                 |na A B a s hprodty ha c IH|A B s c IH hc].
  - destruct (wf_cofixpoint_ind_arity hwf hnth) as [Δ [ind [u [l e]]]].
    rewrite e. apply ar_arity.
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
    induction c as [mfix idx decl hnth hwf
                   |na A B a s hprodty ha c IH|A B s c IH hc].
    - exact (ind_arity_upto_intro (wf_cofixpoint_ind_arity hwf hnth)).
    - exact (hprod Γ' na A B a s hprodty ha IH).
    - destruct IH as [Δ [ind [u [l ch]]]].
      exists Δ, ind, u, l. eapply chain_snoc; [exact ch|].
      exists s. exact hc. }
  exact (hns Γ S (hinv Γ (tSort S) h)).
Qed.

Theorem whnf_type_shape
  (hCtor : @no_ctor_spine_type_at_sort cf Σ)
  (hLam : no_lambda_at_sort)
  (hCoFix : no_cofix_spine_at_sort) :
  WhnfTypeShapeStatement Σ.
Proof using wfΣ.
  intros Γ A s w hA.
  destruct w as [t wne|s0|na A0 B0|na A0 t|i univ args|i k u args|mfix idx args].
  - right. right. exact wne.
  - left. left. exists s0. reflexivity.
  - left. right. exists na, A0, B0. reflexivity.
  - exfalso. exact (hLam _ _ _ _ _ hA).
  - right. left. exists i, univ, args. reflexivity.
  - exfalso. exact (no_constructor_at_sort_from hCtor _ i k u args _ hA).
  - exfalso. exact (hCoFix _ _ _ _ _ hA).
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

    Consumed by Conversion/Legacy/PCUICAlgoConvComplete.v as [hSortChain], where
    [refl_at_sort] and [refl_at_prod] discharge reflexivity's [cd_Sort] and
    [cd_Prod] branches from it and from nothing else.  Two branches for one
    residue is the reason it is stated over an arbitrary base sort. *)
Definition sort_chain_leq : Type :=
  forall Γ s0 S,
    sort_chain Σ Γ s0 (tSort S) -> compare_sort Σ Conv s0 S.

Theorem whnf_type_shape_of_reach
  (hReach : @arity_reach_not_sort cf Σ)
  (hLam : no_lambda_at_sort) :
  WhnfTypeShapeStatement Σ.
Proof using wfΣ.
  exact (whnf_type_shape (no_ctor_spine_type_at_sort_from_reach hReach) hLam
           (no_cofix_spine_at_sort_from_reach hReach)).
Qed.

End Shape.
