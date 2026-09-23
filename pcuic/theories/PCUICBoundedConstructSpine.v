(* Distributed under the terms of the MIT license. *)
(** Constructor-spine inversion inside the proof of endpoint typing.

    Given a TYPING derivation of a constructor application, this recovers the
    declaration, the instance's consistency, the arguments as an
    [arity_spine] along the constructor's declared type, and a SORTED
    conversion from the type that spine lands at to the assigned type.

    PCUICConstructSpine.construct_app_arity_spine_sorted already does this and
    returns a [typed_cumul_path] instead of a sorted conversion. That
    difference is the whole point. A path has to be collapsed before Property
    1 can be applied to its two ends, collapsing it needs each node typed at
    the next edge's sort, and that is endpoint typing, which a case of
    [cumul_typing] may not assume. Here the walk never holds a path: every
    [type_Cumul] step of the derivation is turned into a sorted conversion
    straight away by BOUNDED endpoint typing, legitimate because such a step
    is a sub-derivation of the derivation being analysed, and consecutive
    steps are composed by [sconv_trans].

    So the recursion is on the SIZE of the typing derivation, [typing_size']
    of PCUICCumulSize.v, which is the measure the simultaneous recursion
    [typing_cumulSpec0_size_ind] decreases. The three cases that survive
    [ctor_clash] are the three of [construct_app_type]: an application, the
    constructor itself, and a type change. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICEquality
  PCUICValidity PCUICValidityCase PCUICValidityCtor PCUICWfUniverses
  PCUICClosedTyp PCUICSortRelevance PCUICTypeJoin PCUICIndSpine
  PCUICInjectivity PCUICBoundedEndpoint PCUICSortedInjectivity
  PCUICSortedTelescope PCUICConstructSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICTypeShape.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section BoundedConstructSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ) (hInj : SortedTypeCtorInjStatement Σ).

(** What the walk returns at each stage: the spine so far, and the sorted
    conversion from the type it landed at to the assigned one. The result's
    own sorting is [sconv_left] of that conversion, so a caller feeding its
    previous result back in as the next telescope has it. *)
Definition ctor_spine_at (Γ : context) (ind : inductive) (k : nat)
    (u : Instance.t) (args : list term) (T : term) : Type :=
  ∑ mdecl idecl cdecl T0 sT0,
    declared_constructor Σ (ind, k) mdecl idecl cdecl
    × consistent_instance_ext Σ (ind_universes mdecl) u
    × arity_spine (Σ := Σ) Γ (type_of_constructor mdecl cdecl (ind, k) u) args T0
    × sconv Σ Γ T0 T sT0.

(** The residual type of a constructor spine is a telescope over the
    constructor's own inductive, which is what makes the telescope step
    applicable: its conclusion is rigid. *)
Lemma ctor_spine_residual {Γ ind k u args mdecl idecl cdecl T0} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  arity_spine (Σ := Σ) Γ (type_of_constructor mdecl cdecl (ind, k) u) args T0 ->
  ∑ Δ' l', T0 = it_mkProd_or_LetIn Δ' (mkApps (tInd ind u) l').
Proof using wfΣ.
  intros declc sp.
  destruct (type_of_constructor_shape (u := u) declc) as (Δ & l & heq & _).
  rw heq in sp.
  destruct (arity_spine_ind_concl Δ sp) as (Δ' & l' & e0 & _ & _).
  exists Δ', l'. exact e0.
Qed.

Lemma construct_spine_bounded {m : nat} :
  forall {n} (gaps : GapsBelow Σ n) Γ t T (d : Σ ;;; Γ |- t : T),
    typing_size' d <= m -> typing_size' d < n ->
    forall ind k u args, t = mkApps (tConstruct ind k u) args ->
    ctor_spine_at Γ ind k u args T.
Proof using wfΣ hSorts hInj.
  induction m as [m IHm] using Wf_nat.lt_wf_rect.
  intros n gaps Γ t T d hm hn ind k u args heq.
  (* [depelim] rather than [destruct]: the environment is an INDEX of the
     typing family, and [destruct] abstracts it, which silently replaces the
     section's [Σ] in the goal by a fresh one. *)
  depelim d; try ctor_clash.
  1:{ (* type_App: the last argument extends the function's spine *)
    destruct (mkApps_tConstruct_eq_tApp (eq_sym heq)) as [args' [-> e]].
    unshelve epose proof
      (ih := IHm (typing_size' d2) _ n gaps Γ _ _ d2 (le_n _) _ ind k u0 args' e).
    1,2: cbn in hm, hn |- *; lia.
    destruct ih as (mdecl & idecl & cdecl & T0 & sT0 & declc & cu & sp & hsc).
    destruct (ctor_spine_residual declc sp) as (Δ' & l' & e0). subst T0.
    destruct (telescope_app_sconv_of hSorts hInj Γ Δ' (mkApps (tInd ind u0) l')
                na A B sT0 s u (inl (rigid_concl_ind ind u0 l'))
                (sconv_left hsc) hsc d1 d3) as (T1 & s1 & sp1 & hsc1).
    exists mdecl, idecl, cdecl, T1, s1.
    exact (declc, (cu, (arity_spine_snoc sp sp1, hsc1))). }
  1:{ (* type_Construct: the spine is empty and the type is the declared one *)
    cbn in heq. destruct (mkApps_nisApp (eq_sym heq) eq_refl) as [e' ->].
    noconf e'.
    destruct (validity_Construct (wfΣ := wfΣ) a d c) as (_ & sT & hT & _).
    cbn in hT.
    exists mdecl, idecl, cdecl, (type_of_constructor mdecl cdecl (ind, i) u), sT.
    exact (d, (c, (arity_spine_nil _ _, sconv_refl hT))). }
  (* type_Cumul: the step is a SUB-DERIVATION, so bounded endpoint typing
     sorts it, and [sconv_trans] composes it with the walk's conversion. This
     is the only use of [gaps] in the whole walk. *)
  unshelve epose proof
    (ih := IHm (typing_size' d1) _ n gaps Γ _ _ d1 (le_n _) _ ind k u args heq).
  1,2: cbn in hm, hn |- *; lia.
  destruct ih as (mdecl & idecl & cdecl & T0 & sT0 & declc & cu & sp & hsc).
  assert (hlt : cumul_size c < n) by (cbn in hn |- *; lia).
  exists mdecl, idecl, cdecl, T0, sT0.
  exact (declc, (cu, (sp, sconv_trans hSorts hsc (sconv_of_step gaps c hlt)))).
Qed.

(** The form a case of [cumul_typing] uses: the rule hands it the typing
    premise, and the bound is the size of the conversion derivation being
    analysed, so what has to be checked at the call site is only that the
    premise is smaller, which [cumul_size] gives by computation. *)
Corollary construct_spine_of_typing {n} (gaps : GapsBelow Σ n) {Γ ind k u args T}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args : T) :
  typing_size' d < n -> ctor_spine_at Γ ind k u args T.
Proof using wfΣ hSorts hInj.
  intro hn.
  exact (construct_spine_bounded (m := typing_size' d) gaps Γ _ T d
           (le_n _) hn ind k u args eq_refl).
Qed.

End BoundedConstructSpine.
