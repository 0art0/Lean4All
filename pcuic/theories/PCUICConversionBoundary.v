(* Distributed under the terms of the MIT license. *)
(** Conversion boundary for the rules of [cumulSpec0].

    Each lemma reconstructs the conversion boundary from the rule's premises and
    from the boundaries of its recursive comparisons. The proofs use context
    conversion, substitution, substitution congruence, and universe substitution;
    they introduce no normalization or injectivity assumptions.

    Proved cases: structural rules, proof irrelevance, eta, sorts, constants,
    saturated inductives and constructors, application, products, lambdas, lets, fixpoint and
    cofixpoint congruence, beta, zeta, local and global unfolding, and fixpoint
    unfolding.

    [Typing/PCUICUnivInstanceCongr] supplies the congruence that relates one
    term at two equal universe instances, including stored sort annotations.
    [PCUICCtxInst] supplies transport of dependent argument walks, including
    lets and differing universe instances.

    Remaining cases: case and projection congruence,
    cofixpoint unfolding under a projection, and projection reduction.
    The iota cases are proved in [PCUICBranchInstantiation] and
    [PCUICIrrelevantIota]. [cumul_typing] is not yet stated: those cases must be discharged
    before the induction can be closed.

    Temporary arities forbid elimination ([PCUICUnfinishedInductives]).
    [PCUICCompletion] transports declaration typing into the completed block,
    using the guard checker's completion-stability contract. *)

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICUnivSubst PCUICEquality PCUICCases PCUICCumulativitySpec PCUICTyping PCUICCumulSize
  PCUICClosed PCUICOnFreeVars PCUICClosedConv PCUICClosedTyp
  PCUICSubslet PCUICSubstitution PCUICWeakeningTyp
  PCUICContextConversionTyp PCUICSubstCongr PCUICFixTyping
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICUnivSubstitutionTyp
  PCUICWfUniverses PCUICUnivSubstitutionConv PCUICCtxInst PCUICTelescopeWf
  PCUICUnfinishedInductives PCUICCompletion PCUICContextSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICUnivInstanceCongr.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.


Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(** Two universe facts about [Sort.super].  They are local copies: the tree
    proves them in PCUICWfUniverses.v and PCUICCumulTypingCore.v, both far
    downstream of this file, and they are two lines of pure universe
    bookkeeping.  PCUICUnivInstanceCongr.v already keeps a copy of the second
    for the same reason. *)
Lemma wf_sort_super' {cf} {Σ : global_env_ext} {u} :
  wf_sort Σ u -> wf_sort Σ (Sort.super u).
Proof.
  destruct u; cbn.
  1,2: intros _ l hin%LevelExprSet.singleton_spec; subst l;
    apply global_ext_levels_InSet.
  intros Hl l hin.
  eapply Universes.spec_map_succ in hin as [x' [int ->]].
  simpl. now specialize (Hl _ int).
Qed.

Lemma compare_sort_super' {cf} {Σ : global_env_ext} {s s'} :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv (Sort.super s) (Sort.super s').
Proof.
  intro h. apply leq_sort_antisym; apply leq_sort_super, eq_leq_sort;
    [exact h|now symmetry].
Qed.

(** A stored sort is now COMPARED by every congruence, so the two nodes carry
    sorts that are equal under the constraints and not identical.  Retyping the
    right node needs three facts about such a pair: it is preserved by
    [sort_of_product], it is symmetric, and it leaves a sort's relevance
    alone, which is what [type_Prod] and [type_Lambda] read off the binder. *)
Lemma compare_sort_product' {cf} {Σ : global_env_ext} {s1 s1' s2 s2'} :
  compare_sort Σ Conv s1 s1' -> compare_sort Σ Conv s2 s2' ->
  compare_sort Σ Conv (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2').
Proof.
  intros h1 h2. apply leq_sort_antisym; apply leq_sort_product_mon;
    apply eq_leq_sort; auto; now symmetry.
Qed.

Lemma compare_sort_sym' {cf} {Σ : global_env_ext} {s s'} :
  compare_sort Σ Conv s s' -> compare_sort Σ Conv s' s.
Proof. cbn. intro h. now symmetry. Qed.

Lemma compare_sort_relevance {cf} {Σ : global_env_ext} {s s'} :
  compare_sort Σ Conv s s' -> relevance_of_sort s = relevance_of_sort s'.
Proof. intro h. eapply leq_relevance_eq. now apply eq_leq_sort. Qed.

Section ConversionBoundary.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The binder's judgement at a sort equal to the one it records: the domain
    is retyped and the relevance is unchanged. *)
Lemma conv_boundary_vass_sort {Γ} {na na' : aname} {s s' A A'} :
  eq_binder_annot na na' -> compare_sort Σ Conv s s' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s' ->
  lift_typing typing Σ Γ (j_vass_s na' A' s').
Proof using Type.
  intros eqna eqs [_ (s0 & _ & [[e hrel]])] hA'. cbn in e. subst s0.
  rw /eq_binder_annot in eqna. rw -eqna.
  refine (tt, (s'; (hA', (box (conj eq_refl _))))).
  rw -(compare_sort_relevance eqs). exact hrel.
Qed.

Definition conv_boundary Γ t u A := (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).

(* ========================================================================= *)
(** ** The structural rules                                                  *)
(* ========================================================================= *)

Lemma conv_boundary_Trans {Γ t u v A} : conv_boundary Γ t u A -> conv_boundary Γ u v A -> conv_boundary Γ t v A.
Proof using Type. intros [ht _] [_ hv]. exact (ht, hv). Qed.

Lemma conv_boundary_Sym {Γ t u A} : conv_boundary Γ t u A -> conv_boundary Γ u t A.
Proof using Type. intros [ht hu]. exact (hu, ht). Qed.

Lemma conv_boundary_Refl {Γ t A} : Σ ;;; Γ |- t : A -> conv_boundary Γ t t A.
Proof using Type. intro h. exact (h, h). Qed.

Lemma conv_boundary_Cumul {Γ t u A B s} :
  conv_boundary Γ t u A ->
  Σ ;;; Γ |- B : tSort s ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
  conv_boundary Γ t u B.
Proof using Type.
  intros [ht hu] hB hAB.
  split; (eapply type_Conv; [eassumption|exact hB|exact hAB]).
Qed.

(* ========================================================================= *)
(** ** The rules that carry both endpoints outright                          *)
(*                                                                           *)
(*  Proof irrelevance and the two eta rules relate two terms already typed at *)
(*  the conclusion's type, so nothing is left to do in these cases, which is  *)
(*  what the criterion for the annotation was meant to achieve.               *)
(* ========================================================================= *)

(** Lean's quotient reductions type both endpoints as premises. *)
Lemma conv_boundary_quot {Γ t u A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A -> conv_boundary Γ t u A.
Proof using Type. intros ht hu. exact (ht, hu). Qed.

Lemma conv_boundary_PI {Γ t u A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A -> conv_boundary Γ t u A.
Proof using Type. intros ht hu. exact (ht, hu). Qed.

Lemma conv_boundary_η_fun {Γ na t u A B sA sB} :
  Σ ;;; Γ |- t : tProd na sA sB A B ->
  Σ ;;; Γ |- u : tProd na sA sB A B ->
  conv_boundary Γ t u (tProd na sA sB A B).
Proof using Type. intros ht hu. exact (ht, hu). Qed.

Lemma conv_boundary_η_record {Γ t u ind univ args} :
  Σ ;;; Γ |- t : tInd ind univ args ->
  Σ ;;; Γ |- u : tInd ind univ args ->
  conv_boundary Γ t u (tInd ind univ args).
Proof using Type. intros ht hu. exact (ht, hu). Qed.

(* ========================================================================= *)
(** ** Sorts                                                                 *)
(*                                                                           *)
(*  [cumul_Sort] concludes at [tSort (Sort.super s')], the RIGHT sort's       *)
(*  successor, so it is the LEFT endpoint that has to move: [type_Sort]      *)
(*  gives it at [tSort (Sort.super s)].                                      *)
(* ========================================================================= *)

Lemma conv_boundary_Sort {Γ s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  compare_sort Σ Conv s s' ->
  conv_boundary Γ (tSort s) (tSort s') (tSort (Sort.super s')).
Proof using Type.
  intros hΓ hs hs' hss'.
  split; [|now apply type_Sort].
  eapply type_Conv with (A := tSort (Sort.super s))
                         (s := Sort.super (Sort.super s')).
  - now apply type_Sort.
  - apply type_Sort; [exact hΓ|now apply wf_sort_super'].
  - apply cumul_Sort; [exact hΓ|now apply wf_sort_super'
                      |now apply wf_sort_super'|now apply compare_sort_super'].
Qed.

(* ========================================================================= *)
(** ** The redex of every reduction rule                                     *)
(*                                                                           *)
(*  These are the LEFT endpoints of the computation rules.  Each is the       *)
(*  corresponding [type_*] rule applied to premises the rule already carries, *)
(*  which is the annotation's payoff: no inversion and no injectivity.        *)
(* ========================================================================= *)

Lemma typing_beta_redex {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ ,, vass na sA A |- t : B ->
  Σ ;;; Γ |- a : A ->
  Σ ;;; Γ |- tApp na sA sB A B (tLambda na sA sB A B t) a : B {0 := a}.
Proof using Type.
  intros hj hB ht ha.
  eapply type_App; [exact hj|exact hB| |exact ha].
  now eapply type_Lambda.
Qed.

Lemma typing_zeta_redex {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ,, vdef na sA a A |- t : B ->
  Σ ;;; Γ ,, vdef na sA a A |- B : tSort sB ->
  Σ ;;; Γ |- tLetIn na sA a A t B : B {0 := a}.
Proof using Type. intros hj ht hB. eapply type_LetIn; eassumption. Qed.

Lemma typing_rel_redex {Γ i decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  Σ ;;; Γ |- tRel i : lift0 (S i) decl.(decl_type).
Proof using Type. intros hΓ hnth. now eapply type_Rel. Qed.

(* ------------------------------------------------------------------------- *)
(** *** The three reductions whose reduct is a substitution                   *)
(*                                                                           *)
(*  Beta, zeta and a let-bound variable are the computation rules whose       *)
(*  reduct needs nothing beyond the block this file sits on: substitution for *)
(*  typing gives the first two, and weakening the third, in each case at the  *)
(*  very type the rule concludes at. Fixpoint and constant unfolding are      *)
(*  proved below using recursive substitution and universe substitution.      *)
(* ------------------------------------------------------------------------- *)

Lemma conv_boundary_beta {Γ na A t a B sA sB na' A' B' sA' sB'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort sB ->
  Σ ;;; Γ ,, vass na sA A |- t : B ->
  Σ ;;; Γ |- a : A ->
  Σ ;;; Γ |- tLambda na' sA' sB' A' B' t : tProd na sA sB A B ->
  conv_boundary Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' t) a) (t {0 := a}) (B {0 := a}).
Proof using wfΣ gc gcc positivity_stable.
  intros hj hB ht ha hl.
  split; [now eapply type_App|].
  exact (substitution0 (wfΣ := wfΣ) ht ha).
Qed.

Lemma conv_boundary_zeta {Γ na A t a B sA sB} :
  lift_typing typing Σ Γ (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ,, vdef na sA a A |- t : B ->
  Σ ;;; Γ ,, vdef na sA a A |- B : tSort sB ->
  conv_boundary Γ (tLetIn na sA a A t B) (t {0 := a}) (B {0 := a}).
Proof using wfΣ gc gcc positivity_stable.
  intros hj ht hB.
  split; [now eapply typing_zeta_redex|].
  (* the let's own body, substituted for the variable it binds *)
  exact (substitution_let (wfΣ := wfΣ) ht).
Qed.

(** The reduct is the declaration's body, lifted past the declaration itself
    and everything in front of it.  [wf_local] types a declaration at the sort
    it records, and weakening keeps that sort, so the lifted body is typed at
    the lifted type with no inversion. *)
Lemma conv_boundary_rel {Γ i body decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  decl.(decl_body) = Some body ->
  conv_boundary Γ (tRel i) (lift0 (S i) body) (lift0 (S i) decl.(decl_type)).
Proof using wfΣ gc gcc positivity_stable.
  intros hΓ hnth hbody.
  split; [now eapply typing_rel_redex|].
  pose proof (hj := All_local_env_nth_error_weaken wfΣ hΓ hnth).
  destruct decl as [dna dbody dty ds]; cbn in hbody |- *.
  subst dbody. cbn in hj. exact (unlift_TermTyp hj).
Qed.

(** Unfolding substitutes the mutually recursive definitions into the body;
    [PCUICFixTyping] also transports this typing through the annotated spine. *)
Lemma conv_boundary_fix {Γ mfix idx args narg fn T} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  conv_boundary Γ (mkApps (tFix mfix idx) args) (mkApps fn args) T.
Proof using wfΣ gc gcc positivity_stable.
  intros ht hu. split; [exact ht|].
  exact (unfold_fix_apps_typing ht hu).
Qed.

(** A constant's typing supplies the consistency of its instance, even when
    the last rule in its typing derivation is a change of type. *)
Lemma conv_boundary_Const_consistent {Γ c u T} :
  Σ ;;; Γ |- tConst c u : T ->
  ∑ decl, declared_constant Σ c decl
    × consistent_instance_ext Σ decl.(cst_universes) u.
Proof using Type.
  clear wfΣ. intros h. depind h.
  - exists decl. split; assumption.
  - exact IHh1.
  - exact IHh1.
  - exact IHh1.
Qed.

Lemma conv_boundary_delta {Γ c decl body u} :
  declared_constant Σ c decl ->
  Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
  decl.(cst_body) = Some body ->
  conv_boundary Γ (tConst c u) body@[u] decl.(cst_type)@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros hd ht hb. split; [exact ht|].
  pose proof (ond := on_declared_constant wfΣ hd).
  destruct (conv_boundary_Const_consistent ht) as [decl' [hd' cu]].
  unshelve eapply declared_constant_to_gen in hd; tea.
  unshelve eapply declared_constant_to_gen in hd'; tea.
  assert (heq : decl = decl') by (eapply declared_constant_inj; eassumption).
  subst decl'.
  destruct ond as [ond _]. rw hb in ond.
  pose proof (hbody := unlift_TermTyp ond). cbn in hbody.
  eapply (weaken_ctx (Γ := []) Γ (typing_wf_local ht)).
  exact (typing_subst_instance_decl Σ [] body decl.(cst_type) c
    (ConstantDecl decl) u wfΣ hd hbody cu).
Qed.

(** Universe instances of a declared type are independently sorted in the
    ambient context. Syntactic congruence then compares every annotation of
    these types, after moving the right sort to the left sort. *)
Lemma conv_boundary_decl_sorting {Γ t s c decl u} :
  wf_local Σ Γ ->
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ;;; [] |- t : tSort s ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  Σ ;;; Γ |- t@[u] : tSort s@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd ht hu.
  eapply (weaken_ctx (Γ := []) Γ hw).
  exact (typing_subst_instance_decl Σ [] t (tSort s) c decl u wfΣ hd ht hu).
Qed.

Lemma conv_boundary_decl_type_conv {Γ t s c decl u u'} :
  wf_local Σ Γ ->
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ;;; [] |- t : tSort s ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  cumulSpec0 typing Σ Γ Conv t@[u'] t@[u] (tSort s@[u]).
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd ht hu hu' hc.
  pose proof (hleft := conv_boundary_decl_sorting hw hd ht hu).
  pose proof (hright := conv_boundary_decl_sorting hw hd ht hu').
  pose proof (ws := typing_wf_sort wfΣ hleft).
  pose proof (ws' := typing_wf_sort wfΣ hright).
  assert (cs : compare_sort Σ Conv s@[u'] s@[u]).
  { eapply (compare_sort_substu _ Conv). now symmetry. }
  (* the universe instance congruence, at the declaration's own universes;
     the term is stored there, so [instance_conv_decl] applies with no
     substitution and the ambient context is only weakened into *)
  pose proof (cg := instance_conv_decl (Γ := Γ) hd ht hu' hu
                      ltac:(now symmetry) hw).
  eapply cumul_Cumul; [exact cg| |].
  - exact (type_Sort Σ Γ s@[u] hw ws).
  - now apply cumul_Sort.
Qed.

Lemma conv_boundary_Const {Γ c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  conv_boundary Γ (tConst c u) (tConst c u') decl.(cst_type)@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hu hu' hc. split; [now eapply type_Const|].
  destruct (on_declared_constant wfΣ hd) as ((_ & s & hs & _) & _).
  cbn in hs.
  assert (hl : lookup_env Σ.1 c = Some (ConstantDecl decl)).
  { unshelve eapply declared_constant_to_gen in hd; tea. }
  eapply type_Conv.
  - now eapply type_Const.
  - exact (conv_boundary_decl_sorting hw hl hs hu).
  - exact (conv_boundary_decl_type_conv hw hl hs hu hu' hc).
Qed.

Lemma conv_boundary_Sort_wf {Γ s T} : Σ ;;; Γ |- tSort s : T -> wf_sort Σ s.
Proof using Type. clear wfΣ. intro h. depind h; eauto. Qed.

(** A lift node records its code's sort, its target sort and their order. *)
Lemma inversion_tUp {Γ s s' A T} :
  Σ ;;; Γ |- tUp s s' A : T ->
  (Σ ;;; Γ |- A : tSort s) × wf_sort Σ s' × leq_sort (global_ext_constraints Σ) s s'.
Proof using Type. clear wfΣ. intro h. depind h; eauto. Qed.

Lemma conv_boundary_ind_telescope {Γ i mdecl idecl u} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  wf_local Σ (Γ ,,, ind_telescope mdecl idecl u) × wf_sort Σ idecl.(ind_sort)@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hu.
  destruct (on_declared_inductive hd) as [_ oib].
  destruct (onArity oib) as (_ & s & hs & _). cbn in hs.
  assert (hl : lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl mdecl)).
  { destruct hd as [hm _]. unshelve eapply declared_minductive_to_gen in hm; tea. }
  pose proof (ht := typing_subst_instance_decl Σ [] _ _ _ _ u wfΣ hl hs hu).
  rw (ind_arity_eq oib) !subst_instance_it_mkProd_or_LetIn in ht.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ ht) as [T hidx].
  rw app_context_nil_l in hidx.
  pose proof (hctx := it_mkProd_or_LetIn_wf_local _ _ _ _ _ hidx).
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ hidx) as [T' hsort].
  split.
  - unfold ind_telescope. change (wf_local Σ (Γ ,,, map (subst_instance u) (ind_params mdecl ,,, ind_indices idecl))).
    rw /app_context map_app.
    exact (PCUICWeakeningTyp.weaken_wf_local Γ hw hctx).
  - exact (conv_boundary_Sort_wf hsort).
Qed.

(** The declared telescopes, at the declaration's OWN universes.  This is
    [conv_boundary_ind_telescope] and [conv_boundary_cstr_telescope] with the instantiation step
    dropped: it is what the universe instance congruence asks for, since a
    declaration's terms are typed there and nowhere else. *)
Lemma conv_boundary_ind_telescope_decl {i mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  wf_local (Σ.1, mdecl.(ind_universes))
    (mdecl.(ind_params) ,,, idecl.(ind_indices)).
Proof using wfΣ gc gcc positivity_stable.
  intro hd.
  destruct (on_declared_inductive hd) as [_ oib].
  destruct (onArity oib) as (_ & s & hs & _). cbn in hs.
  rw (ind_arity_eq oib) in hs.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ hs) as [T hidx].
  rw app_context_nil_l in hidx.
  exact (it_mkProd_or_LetIn_wf_local _ _ _ _ _ hidx).
Qed.

Lemma conv_boundary_cstr_telescope_decl {i k md id cd} :
  declared_constructor Σ (i,k) md id cd ->
  wf_local (Σ.1, md.(ind_universes)) (md.(ind_params) ,,, cd.(cstr_args)).
Proof using wfΣ gc gcc positivity_stable.
  intro hd.
  destruct (on_declared_constructor hd) as [[omi oib] [cs [hcs oc]]].
  destruct (on_ctype oc) as (_ & s & hs & _). cbn in hs.
  assert (hn : md.(ind_bodies) <> []).
  { intro he. pose proof hd as hd0. destruct hd0 as [[hm hi] hc].
    apply nth_error_Some_length in hi. rw he in hi. cbn in hi. lia. }
  pose proof (ht := typing_complete (Σ := (Σ.1, md.(ind_universes))) wfΣ
                      (proj1 (proj1 hd)) hn hs).
  rw (cstr_eq oc) in ht.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ ht) as [T hargs].
  rw app_context_nil_l in hargs.
  exact (it_mkProd_or_LetIn_wf_local _ _ _ _ _ hargs).
Qed.

Lemma conv_boundary_ind_lookup {i mdecl idecl} :
  declared_inductive Σ i mdecl idecl ->
  lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl mdecl).
Proof using wfΣ.
  intro hd. destruct hd as [hm _].
  unshelve eapply declared_minductive_to_gen in hm; tea.
Qed.

Lemma conv_boundary_ind_exact {Γ i u args T md id} :
  declared_inductive Σ i md id -> Σ ;;; Γ |- tInd i u args : T ->
  Σ ;;; Γ |- tInd i u args : tSort id.(ind_sort)@[u].
Proof using wfΣ gc.
  intros hd ht. depind ht.
  - assert (he : mdecl = md /\ idecl = id).
    { pose proof hd as h1.
      match goal with h : declared_inductive _ _ mdecl idecl |- _ => pose proof h as h2 end.
      unshelve eapply declared_inductive_to_gen in h1; tea.
      unshelve eapply declared_inductive_to_gen in h2; tea.
      eapply declared_inductive_inj; eassumption. }
    destruct he as [-> ->]. now eapply type_Ind.
  - eauto.
  - eauto.
  - eauto.
Qed.

(** [conv_boundary_ind_exact] in the environment a DECLARATION is checked in.  Typing is
    syntax directed, so a saturated [tInd] node is typed at its block's sort
    wherever it is typed at all, and declaredness reads [Σ.1] alone, which the
    two environments share. *)
Lemma conv_boundary_ind_exact_decl {univs Γ i u args T md id} :
  declared_inductive Σ i md id ->
  (Σ.1, univs) ;;; Γ |- tInd i u args : T ->
  (Σ.1, univs) ;;; Γ |- tInd i u args : tSort id.(ind_sort)@[u].
Proof using wfΣ gc.
  intros hd ht. depind ht.
  - assert (he : mdecl = md /\ idecl = id).
    { pose proof hd as h1.
      match goal with
        h : declared_inductive _ _ mdecl idecl |- _ => pose proof h as h2 end.
      unshelve eapply declared_inductive_to_gen in h1; tea.
      unshelve eapply declared_inductive_to_gen in h2; tea.
      eapply declared_inductive_inj; eassumption. }
    destruct he as [-> ->]. now eapply type_Ind.
  - eauto.
  - eauto.
  - eauto.
Qed.

(** The constructor's conclusion at the block's OWN universes, which is
    [conv_boundary_cstr_conclusion] with the instantiation step dropped, as
    [conv_boundary_cstr_telescope_decl] is [conv_boundary_cstr_telescope].  The sort is the block's,
    read at the abstract instance the declared conclusion carries; instantiating
    it composes the two instance substitutions, which is
    [subst_instance_id_mdecl]'s business. *)
Lemma conv_boundary_cstr_conclusion_decl {i k mdecl idecl cdecl} :
  declared_constructor Σ (i,k) mdecl idecl cdecl ->
  (Σ.1, mdecl.(ind_universes)) ;;; mdecl.(ind_params) ,,, cdecl.(cstr_args) |-
    cstr_concl i.(inductive_mind) mdecl i.(inductive_ind) cdecl
      : tSort idecl.(ind_sort)@[abstract_ind_instance mdecl].
Proof using wfΣ gc gcc positivity_stable.
  intro hd.
  destruct (on_declared_constructor hd) as [[omi oib] [cs [hcs oc]]].
  destruct (on_ctype oc) as (_ & s & hs & _). cbn in hs.
  assert (hn : mdecl.(ind_bodies) <> []).
  { intro he. pose proof hd as hd0. destruct hd0 as [[hm hi] hc].
    apply nth_error_Some_length in hi. rw he in hi. cbn in hi. lia. }
  pose proof (ht := typing_complete (Σ := (Σ.1, mdecl.(ind_universes))) wfΣ
                      (proj1 (proj1 hd)) hn hs).
  rw (cstr_eq oc) in ht.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ ht) as [T hargs].
  rw app_context_nil_l in hargs.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ hargs) as [T' hconcl].
  unfold cstr_concl in hconcl |- *.
  destruct i as [kn i]. cbn in hd, hconcl |- *.
  eapply conv_boundary_ind_exact_decl; [exact (proj1 hd)|exact hconcl].
Qed.

Lemma cstr_concl_subst {i md cd u args s} :
  consistent_instance_ext Σ md.(ind_universes) u ->
  context_subst (cstr_telescope i md cd u) args s ->
  subst0 s (cstr_concl i.(inductive_mind) md i.(inductive_ind) cd)@[u] =
    cstr_node_type i md cd u args.
Proof using Type.
  intros hu hc. destruct i as [kn i].
  unfold cstr_concl. cbn -[subst_instance_instance abstract_ind_instance].
  pose proof (subst_instance_id_mdecl Σ u md hu) as hui.
  change (subst_instance_instance u (abstract_ind_instance md) = u) in hui.
  rw hui.
  unfold cstr_node_type, cstr_node_indices. cbn.
  f_equal. rw !map_app PCUICUnivSubst.map_subst_instance_to_extended_list_k.
  f_equal.
  - pose proof (context_subst_parameters hc) as hp.
    unfold cstr_telescope in hp.
    rw context_assumptions_subst_instance PCUICLiftSubst.map_subst_instance_to_extended_list_k
      length_map in hp. exact hp.
  - apply map_ext. intro t.
    exact (context_subst_subst_expand_lets _ _ _ _ _ hc).
Qed.

(** Constructor telescopes are checked in the temporary arity environment.
    Completion transports the declaration before universe instantiation. *)
Lemma conv_boundary_cstr_conclusion {Γ i k mdecl idecl cdecl u} :
  wf_local Σ Γ -> declared_constructor Σ (i,k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  Σ ;;; Γ ,,, cstr_telescope i mdecl cdecl u |-
    (cstr_concl i.(inductive_mind) mdecl i.(inductive_ind) cdecl)@[u]
      : tSort idecl.(ind_sort)@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hu.
  destruct (on_declared_constructor hd) as [[omi oib] [cs [hcs oc]]].
  destruct (on_ctype oc) as (_ & s & hs & _). cbn in hs.
  assert (hn : mdecl.(ind_bodies) <> []).
  { intro he. pose proof hd as hd0. destruct hd0 as [[hm hi] hc].
    apply nth_error_Some_length in hi. rw he in hi. cbn in hi. lia. }
  pose proof (ht := typing_complete (Σ := (Σ.1, mdecl.(ind_universes))) wfΣ (proj1 (proj1 hd)) hn hs).
  assert (hl : lookup_env Σ.1 i.(inductive_mind) = Some (InductiveDecl mdecl)).
  { pose proof hd as hd0. destruct hd0 as [[hm hi] hc]. unshelve eapply declared_minductive_to_gen in hm; tea. }
  pose proof (hti := typing_subst_instance_decl Σ [] _ _ _ _ u wfΣ hl ht hu).
  rw (cstr_eq oc) !subst_instance_it_mkProd_or_LetIn in hti.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ hti) as [T hargs].
  rw app_context_nil_l in hargs.
  destruct (it_mkProd_or_LetIn_body _ _ _ _ _ hargs) as [T' hconcl].
  pose proof (hc := weaken_ctx Γ hw hconcl).
  unfold cstr_concl in hc |- *.
  cbn -[subst_instance_instance abstract_ind_instance] in hc |- *.
  pose proof (subst_instance_id_mdecl Σ u mdecl hu) as hui.
  change (subst_instance_instance u (abstract_ind_instance mdecl) = u) in hui.
  rw hui in hc. rw hui.
  destruct i as [kn i]. cbn in hd, hc |- *.
  eapply conv_boundary_ind_exact; [exact (proj1 hd)|exact hc].
Qed.

Lemma conv_boundary_cstr_telescope {Γ i k md id cd u} :
  wf_local Σ Γ -> declared_constructor Σ (i,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  wf_local Σ (Γ ,,, cstr_telescope i md cd u).
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hu. exact (typing_wf_local (conv_boundary_cstr_conclusion hw hd hu)).
Qed.

Lemma conv_boundary_cstr_type_sorting {Γ i k md id cd u args} :
  wf_local Σ Γ -> declared_constructor Σ (i,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope i md cd u)) ->
  Σ ;;; Γ |- cstr_node_type i md cd u args : tSort id.(ind_sort)@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hu hc.
  pose proof (hbody := conv_boundary_cstr_conclusion hw hd hu).
  pose proof (hs := ctx_inst_subslet (typing_wf_local hbody) hc).
  pose proof (ht := substitution (Δ := []) hs hbody).
  change (Σ ;;; Γ |- subst0 (ctx_inst_sub hc)
    (cstr_concl i.(inductive_mind) md i.(inductive_ind) cd)@[u]
    : tSort id.(ind_sort)@[u]) in ht.
  now rw (cstr_concl_subst hu (ctx_inst_context_subst hc)) in ht.
Qed.

Lemma conv_boundary_Ind {Γ i u u' args args' mdecl idecl} :
  wf_local Σ Γ -> declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (List.rev (ind_telescope mdecl idecl u)) ->
  conv_boundary Γ (tInd i u args) (tInd i u' args') (tSort idecl.(ind_sort)@[u]).
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hu hu' he hc.
  destruct (conv_boundary_ind_telescope hw hd hu) as [hwu wsu].
  destruct (conv_boundary_ind_telescope hw hd hu') as [hwu' wsu'].
  pose proof (hargs := cumul_ctx_inst_left hc).
  pose proof (hargs' := (cumul_ctx_inst_subslet hwu hc).1).
  assert (hargs'' : ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u'))).
  { unfold ind_telescope in hargs' |- *.
    exact (ctx_inst_instances (conv_boundary_ind_lookup hd) hu hu' he hw
             (conv_boundary_ind_telescope_decl hd) hargs'). }
  split; [now eapply type_Ind|].
  eapply type_Conv.
  - now eapply type_Ind.
  - exact (type_Sort Σ Γ _ hw wsu).
  - apply cumul_Sort; try assumption.
    apply (compare_sort_substu _ Conv). now symmetry.
Qed.

Lemma conv_boundary_Construct {Γ i k u u' args args' md id cd} :
  wf_local Σ Γ -> declared_constructor Σ (i,k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (List.rev (cstr_telescope i md cd u)) ->
  conv_boundary Γ (tConstruct i k u args) (tConstruct i k u' args')
    (cstr_node_type i md cd u args).
Proof using wfΣ gc gcc positivity_stable.
  intros hw hd hu hu' he hc.
  pose proof (hwu := conv_boundary_cstr_telescope hw hd hu).
  pose proof (hl := cumul_ctx_inst_left hc).
  destruct (cumul_ctx_inst_subslet hwu hc) as [hr [s [s' [hcs [hcs' hss]]]]].
  (* the LEFT walk carried to the two argument lists at the left instance *)
  pose proof (hbody := conv_boundary_cstr_conclusion hw hd hu).
  pose proof (hT := substitution (Δ := []) (conv_subslet2_left hss) hbody).
  pose proof (cT := typing_subst_congr_list2 hw hwu (cumul_ctx_pb_refl hwu) hss hbody).
  change (Σ ;;; Γ |- subst0 s (cstr_concl i.(inductive_mind) md i.(inductive_ind) cd)@[u]
    : tSort id.(ind_sort)@[u]) in hT.
  change (cumulSpec0 typing Σ Γ Conv
    (subst0 s (cstr_concl i.(inductive_mind) md i.(inductive_ind) cd)@[u])
    (subst0 s' (cstr_concl i.(inductive_mind) md i.(inductive_ind) cd)@[u])
    (tSort id.(ind_sort)@[u])) in cT.
  rw (cstr_concl_subst hu hcs) in hT.
  rw (cstr_concl_subst hu hcs) (cstr_concl_subst hu hcs') in cT.
  (* the RIGHT argument list walked at BOTH instances: the second walk, the two
     substitutions and the relation between them *)
  assert (hrΘ : ctx_inst (typing Σ) Γ args'
    (List.rev (subst_instance u (md.(ind_params) ,,, cd.(cstr_args))))).
  { unfold cstr_telescope in hr. rw -!subst_instance_app_ctx in hr. exact hr. }
  destruct (conv_subslet2_instances_decl (conv_boundary_ind_lookup (proj1 hd)) hu hu' he hw
              (conv_boundary_cstr_telescope_decl hd) (cumul_ctx_inst_refl_typed hrΘ))
    as [hr'Θ [ss [ss' [hcss [hcss' hsub2]]]]].
  rw subst_instance_app_ctx in hr'Θ.
  rw subst_instance_app_ctx in hcss.
  rw subst_instance_app_ctx in hcss'.
  change (ctx_inst (typing Σ) Γ args' (List.rev (cstr_telescope i md cd u'))) in hr'Θ.
  change (context_subst (cstr_telescope i md cd u) args' ss) in hcss.
  change (context_subst (cstr_telescope i md cd u') args' ss') in hcss'.
  (* the declared conclusion, at the two instances, under those two
     substitutions: the universe instance congruence *)
  pose proof (ce := subst_instance_conv_decl2 (conv_boundary_ind_lookup (proj1 hd))
                      (conv_boundary_cstr_conclusion_decl hd) hu hu' he hw hsub2).
  (* the declared sort is read at the abstract instance, so instantiating it
     composes the two instance substitutions *)
  assert (esort : (id.(ind_sort)@[abstract_ind_instance md])@[u] = id.(ind_sort)@[u]).
  { unfold subst_instance. rw subst_instance_univ_two. f_equal.
    exact (subst_instance_id_mdecl Σ u md hu). }
  rw esort in ce.
  rw (cstr_concl_subst hu hcss) (cstr_concl_subst hu' hcss') in ce.
  split; [now eapply type_Construct|].
  eapply type_Conv; [now eapply type_Construct|exact hT|].
  apply cumul_Sym. eapply cumul_Trans; [exact (wf_local_closed_context hw)|exact cT|].
  exact ce.
Qed.

(** The redex of either iota rule is a [tCase], and [type_Case] takes exactly
    the premises the rule carries; the scrutinee's typing is one of them. *)
Lemma typing_case_redex {Γ ci p c brs indices ps mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := case_motive predctx p in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
    mdecl idecl ptm brs ->
  Σ ;;; Γ |- case_type predctx p indices c : tSort ps ->
  Σ ;;; Γ |- tCase ci p c brs : case_type predctx p indices c.
Proof using Type.
  intros predctx ptm hdecl hret hc hside hbrty hres. now eapply type_Case.
Qed.

(* ========================================================================= *)
(** ** What a binder congruence needs, and where each piece comes from        *)
(*                                                                           *)
(*  Each congruence types its LEFT endpoint by the corresponding [type_*]     *)
(*  rule, out of the premises the rule carries, and that half needs nothing   *)
(*  at all.  The RIGHT endpoint needs three facts, and all three are now      *)
(*  theorems of the block this file sits on top of:                           *)
(*                                                                           *)
(*    [conv_boundary_dom_conv]   context conversion for typing, which moves the         *)
(*                     codomain from the left domain to the right one         *)
(*                     (Typing/PCUICContextConversionTyp.v)                   *)
(*    [substitution0]  substitution for typing, which sorts the conclusion's  *)
(*                     type (PCUICSubstitution.v)                            *)
(*    [conv_boundary_subst0_cong] substitution congruence for [cumulSpec0], which       *)
(*                     converts the right endpoint's own type to the          *)
(*                     conclusion's (Typing/PCUICSubstCongr.v)                *)
(* ========================================================================= *)

(** The binder's judgement at a CONVERTED domain, and under a name whose
    relevance agrees: [wf_local] now types a declaration at the sort it records,
    so the relevance travels with the judgement and [eq_binder_annot] is exactly
    what lets it move to the other name. *)
Lemma conv_boundary_vass_conv {Γ} {na na' : aname} {s A A'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  lift_typing typing Σ Γ (j_vass_s na' A' s).
Proof using Type.
  intros eqna [_ (s0 & _ & [[e hrel]])] hA'. cbn in e. subst s0.
  rw /eq_binder_annot in eqna. rw -eqna.
  exact (tt, (s; (hA', (box (conj eq_refl hrel))))).
Qed.

(** The domain's own typing, read off the binder's judgement. *)
Lemma conv_boundary_vass_typ {Γ} {na : aname} {s A} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> Σ ;;; Γ |- A : tSort s.
Proof using Type.
  intros [_ (s0 & hA & [[e _]])]. cbn in e. subst s0. exact hA.
Qed.

(** The two contexts a binder congruence compares, related and well formed.
    [cumul_ctx] relates the SMALLER context to the larger one, so the domain's
    conversion is read right to left. *)
Lemma conv_boundary_dom_cc {Γ} {na na' : aname} {s A A'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  (cumul_ctx Σ (Γ ,, vass na' s A') (Γ ,, vass na s A)
   × wf_local Σ (Γ ,, vass na' s A'))%type.
Proof using wfΣ gc.
  intros eqna hj hA' cA.
  pose proof (hA := conv_boundary_vass_typ hj).
  pose proof (wfΓ := typing_wf_local hA).
  split.
  - constructor; [exact (cumul_ctx_pb_refl wfΓ)|].
    eapply all_decls_alpha_vass; [now symmetry|apply compare_sort_refl|].
    split; [|exact hA].
    eapply cumul_Sym. exact cA.
  - apply (All_local_env_snoc wfΓ). exact (conv_boundary_vass_conv eqna hj hA').
Qed.

Lemma conv_boundary_dom_conv {Γ} {na na' : aname} {s A A' t T} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  Σ ;;; Γ ,, vass na s A |- t : T ->
  Σ ;;; Γ ,, vass na' s A' |- t : T.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna hj hA' cA ht.
  destruct (conv_boundary_dom_cc eqna hj hA' cA) as [hcc wf'].
  exact (context_cumulativity_typing hcc wf' ht).
Qed.


(** The same context facts when the two declarations' SORTS differ too, which
    is what a congruence that compares its stored sorts hands over.  The
    comparison is stated at the LEFT sort, so the right declaration's type is
    carried to the right sort before the pair is built. *)
Lemma conv_boundary_dom_cc_sort {Γ} {na na' : aname} {s s' A A'} :
  eq_binder_annot na na' -> compare_sort Σ Conv s s' -> wf_sort Σ s' ->
  lift_typing typing Σ Γ (j_vass_s na A s) ->
  Σ ;;; Γ |- A' : tSort s ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  (cumul_ctx Σ (Γ ,, vass na' s' A') (Γ ,, vass na s A)
   × wf_local Σ (Γ ,, vass na' s' A'))%type.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna eqs ws' hj hA' cA.
  pose proof (hA := conv_boundary_vass_typ hj).
  pose proof (wfΓ := typing_wf_local hA).
  pose proof (ws := typing_wf_sort wfΣ hA).
  split.
  - constructor; [exact (cumul_ctx_pb_refl wfΓ)|].
    eapply all_decls_alpha_vass; [now symmetry|now apply compare_sort_sym'|].
    split.
    + eapply cumul_sort_move; [exact ws|exact ws'|exact eqs|exact wfΓ|].
      eapply cumul_Sym. exact cA.
    + exact (typing_sort_move ws ws' eqs wfΓ hA).
  - apply (All_local_env_snoc wfΓ).
    exact (conv_boundary_vass_sort eqna eqs hj (typing_sort_move ws ws' eqs wfΓ hA')).
Qed.

(** Substitution congruence at ONE hole, on both the term and its type: this is
    [conv_subst0] followed by substituting the codomain's own conversion along
    the right-hand argument. *)
Lemma conv_boundary_subst0_cong {Γ} {na : aname} {s A B B' sB a a'} :
  Σ ;;; Γ ,, vass na s A |- B : tSort sB ->
  cumulSpec0 typing Σ (Γ ,, vass na s A) Conv B B' (tSort sB) ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ |- a' : A ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv (B {0 := a}) (B' {0 := a'}) (tSort sB).
Proof using wfΣ gc gcc positivity_stable.
  intros hB cB ha ha' ca.
  pose proof (wfext := typing_wf_local hB).
  pose proof (wfΓ := fst (All_local_env_tip wfext)).
  assert (hcl : is_closed_context Γ) by exact (wf_local_closed_context wfΓ).
  eapply cumul_Trans; [exact hcl| |].
  - exact (conv_subst0 (wfΣ := wfΣ) hB ha ha' ca).
  - (* the codomain's own conversion, substituted along [a'] *)
    exact (conv_subslet_subst_conv (Ξ := [vass na s A]) (s := [a']) wfΓ wfext
             (subslet_ass_tip ha') cB).
Qed.

(* ========================================================================= *)
(** ** The congruences                                                       *)
(* ========================================================================= *)

  (** [hj] is the binder's judgement, which [cumul_App] carries as its two
      sibling congruences [cumul_Prod] and [cumul_Lambda] do, and which
      [type_App] carries for the same reason: sorting the RIGHT node's product
      by [type_Prod] needs the binder's relevance, and [wf_local] stores a
      declaration's sort existentially, so it cannot be read back off the
      context.  The alternative would have been to sort the left product by
      the typing boundary and invert it. *)
  Lemma conv_boundary_App {Γ} {na na' : aname} {t t' u u' A A' B B' sA sA' sB sB'} :
    eq_binder_annot na na' ->
    compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
    compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
    lift_typing typing Σ Γ (j_vass_s na A sA) ->
    cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
    conv_boundary Γ A A' (tSort sA) ->
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
    conv_boundary (Γ ,, vass na sA A) B B' (tSort sB) ->
    conv_boundary Γ t t' (tProd na sA sB A B) ->
    cumulSpec0 typing Σ Γ Conv u u' A ->
    conv_boundary Γ u u' A ->
    conv_boundary Γ (tApp na sA sB A B t u) (tApp na' sA' sB' A' B' t' u') (B {0 := u}).
  Proof using wfΣ gc gcc positivity_stable.
    intros eqna esA wsA' esB wsB' hj cA [hA hA'] cB [hB hB'] [ht ht'] cu [hu hu'].
    (* The left endpoint is [type_App] on the left halves, and nothing else. *)
    split; [now eapply type_App|].
    pose proof (wfΓ := typing_wf_local hA).
    pose proof (wsA := typing_wf_sort wfΣ hA).
    pose proof (wsB := typing_wf_sort wfΣ hB).
    (* [type_App] on the right node reads the RIGHT annotations, so each of its
       premises is first carried to the sort that node records. *)
    pose proof (hA'' := typing_sort_move wsA wsA' esA wfΓ hA').
    pose proof (hj' := conv_boundary_vass_sort eqna esA hj hA'').
    destruct (conv_boundary_dom_cc_sort eqna esA wsA' hj hA' cA) as [hcc wfext'].
    assert (hB'' : Σ ;;; Γ ,, vass na' sA' A' |- B' : tSort sB').
    { eapply typing_sort_move; [exact wsB|exact wsB'|exact esB|exact wfext'|].
      exact (context_cumulativity_typing hcc wfext' hB'). }
    assert (hu'' : Σ ;;; Γ |- u' : A')
      by (eapply type_Conv; [exact hu'|exact hA'|exact cA]).
    (* The right head is retyped at the RIGHT node's product, annotations
       included, and [cumul_Prod] is what carries it there. *)
    assert (hprod : Σ ;;; Γ |- tProd na' sA' sB' A' B'
                     : tSort (Sort.sort_of_product sA sB)).
    { eapply typing_sort_move;
        [exact (wf_sort_product wsA' wsB')|exact (wf_sort_product wsA wsB)
        |now apply compare_sort_sym', compare_sort_product'|exact wfΓ|].
      eapply type_Prod; [exact hj'|exact hB'']. }
    assert (ht'' : Σ ;;; Γ |- t' : tProd na' sA' sB' A' B').
    { eapply type_Conv; [exact ht'|exact hprod|].
      eapply cumul_Prod; [exact eqna|exact esA|exact wsA'|exact esB|exact wsB'
                         |exact hj|exact cA|exact cB]. }
    eapply type_Conv.
    - eapply type_App; [exact hj'|exact hB''|exact ht''|exact hu''].
    - exact (substitution0 (wfΣ := wfΣ) hB hu).
    - eapply cumul_Sym. exact (conv_boundary_subst0_cong hB cB hu hu' cu).
  Qed.

(** [cumul_Prod]'s two nodes share their sorts, so the conclusion's type is the
    same on both sides and nothing has to be moved afterwards. *)
Lemma conv_boundary_Prod {Γ} {na na' : aname} {A A' B B' sA sA' sB sB'} :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  conv_boundary Γ A A' (tSort sA) ->
  conv_boundary (Γ ,, vass na sA A) B B' (tSort sB) ->
  conv_boundary Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B')
      (tSort (Sort.sort_of_product sA sB)).
Proof using wfΣ gc gcc positivity_stable.
  intros eqna esA wsA' esB wsB' hj cA [hA hA'] [hB hB'].
  pose proof (wfΓ := typing_wf_local hA).
  pose proof (wsA := typing_wf_sort wfΣ hA).
  pose proof (wsB := typing_wf_sort wfΣ hB).
  split; [now eapply type_Prod|].
  destruct (conv_boundary_dom_cc_sort eqna esA wsA' hj hA' cA) as [hcc wfext'].
  (* the right product is sorted at ITS annotations and then moved *)
  eapply typing_sort_move;
    [exact (wf_sort_product wsA' wsB')|exact (wf_sort_product wsA wsB)
    |now apply compare_sort_sym', compare_sort_product'|exact wfΓ|].
  eapply type_Prod.
  - exact (conv_boundary_vass_sort eqna esA hj (typing_sort_move wsA wsA' esA wfΓ hA')).
  - eapply typing_sort_move; [exact wsB|exact wsB'|exact esB|exact wfext'|].
    exact (context_cumulativity_typing hcc wfext' hB').
Qed.

(** [cumul_Lambda] concludes at the LEFT node's product, so the right endpoint
    is typed at its own and moved by [cumul_Prod] on the same premises. *)
Lemma conv_boundary_Lambda {Γ} {na na' : aname} {A A' B B' t t' sA sA' sB sB'} :
  eq_binder_annot na na' ->
  compare_sort Σ Conv sA sA' -> wf_sort Σ sA' ->
  compare_sort Σ Conv sB sB' -> wf_sort Σ sB' ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  conv_boundary Γ A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  conv_boundary (Γ ,, vass na sA A) B B' (tSort sB) ->
  conv_boundary (Γ ,, vass na sA A) t t' B ->
  conv_boundary Γ (tLambda na sA sB A B t) (tLambda na' sA' sB' A' B' t')
      (tProd na sA sB A B).
Proof using wfΣ gc gcc positivity_stable.
  intros eqna esA wsA' esB wsB' hj cA [hA hA'] cB [hB hB'] [ht ht'].
  pose proof (wfΓ := typing_wf_local hA).
  pose proof (wsA := typing_wf_sort wfΣ hA).
  pose proof (wsB := typing_wf_sort wfΣ hB).
  split; [now eapply type_Lambda|].
  destruct (conv_boundary_dom_cc_sort eqna esA wsA' hj hA' cA) as [hcc wfext'].
  pose proof (hj' := conv_boundary_vass_sort eqna esA hj
                       (typing_sort_move wsA wsA' esA wfΓ hA')).
  assert (hB'' : Σ ;;; Γ ,, vass na' sA' A' |- B' : tSort sB').
  { eapply typing_sort_move; [exact wsB|exact wsB'|exact esB|exact wfext'|].
    exact (context_cumulativity_typing hcc wfext' hB'). }
  eapply type_Conv with (A := tProd na' sA' sB' A' B')
                         (s := Sort.sort_of_product sA sB).
  - eapply type_Lambda; [exact hj'|exact hB''|].
    refine (context_cumulativity_typing hcc wfext' _).
    eapply type_Conv; [exact ht'|exact hB'|exact cB].
  - eapply type_Prod; [exact hj|exact hB].
  - eapply cumul_Sym.
    eapply cumul_Prod; [exact eqna|exact esA|exact wsA'|exact esB|exact wsB'
                       |exact hj|exact cA|exact cB].
Qed.

(* ------------------------------------------------------------------------- *)
(** *** The let congruence                                                    *)
(*                                                                           *)
(*  A let cannot follow the [vass] pattern.  Its body is SUBSTITUTED into the *)
(*  conclusion's type, and a [subslet] entry for a [vdef] IS the             *)
(*  declaration's body, so no [well_subst] sends the left context to the      *)
(*  right one's body.  The gap between [codom {0 := t}] and                   *)
(*  [codom' {0 := t'}] is therefore closed in two steps: the codomain's own   *)
(*  conversion substituted along [t], and then the SAME term substituted      *)
(*  along two related substitutions into two DIFFERENT contexts, which is     *)
(*  what [conv_subslet2] and [typing_subst_congr_list2] relate.               *)
(* ------------------------------------------------------------------------- *)

(** The two [vdef] contexts a let congruence compares.  As at [conv_boundary_dom_cc] the
    conversions are read right to left, and the body's is carried to the LEFT
    declaration's type, which is the converted one. *)
Lemma conv_boundary_vdef_cc {Γ} {na na' : aname} {s s' t t' A A'} :
  eq_binder_annot na na' -> compare_sort Σ Conv s s' -> wf_sort Σ s' ->
  lift_typing typing Σ Γ (Judge (Some t) A (Some s) (Some na.(binder_relevance))) ->
  Σ ;;; Γ |- A' : tSort s -> Σ ;;; Γ |- t' : A ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv t t' A ->
  (cumul_ctx Σ (Γ ,, vdef na' s' t' A') (Γ ,, vdef na s t A)
   × wf_local Σ (Γ ,, vdef na' s' t' A'))%type.
Proof using wfΣ gc gcc positivity_stable.
  intros eqna eqs ws' hj hA' ht' cA ct.
  destruct hj as [ht (s0 & hA & [[e hrel]])]. cbn in ht, hA, e. subst s0.
  pose proof (wfΓ := typing_wf_local hA).
  pose proof (ws := typing_wf_sort wfΣ hA).
  assert (ht'' : Σ ;;; Γ |- t' : A')
    by (eapply type_Conv; [exact ht'|exact hA'|exact cA]).
  assert (ct' : cumulSpec0 typing Σ Γ Conv t' t A').
  { eapply cumul_Cumul; [|exact hA'|exact cA].
    eapply cumul_Sym. exact ct. }
  split.
  - constructor; [exact (cumul_ctx_pb_refl wfΓ)|].
    eapply all_decls_alpha_vdef.
    + now symmetry.
    + now apply compare_sort_sym'.
    + (* the body's conversion, at the LEFT declaration's type *)
      split; [exact ct'|]. eapply type_Conv; [exact ht|exact hA'|exact cA].
    + (* the two types, compared at the sort the LEFT pair records, which is
         the RIGHT declaration's [s'] *)
      split.
      * eapply cumul_sort_move; [exact ws|exact ws'|exact eqs|exact wfΓ|].
        eapply cumul_Sym. exact cA.
      * exact (typing_sort_move ws ws' eqs wfΓ hA).
  - apply (All_local_env_snoc wfΓ). cbn.
    rw /eq_binder_annot in eqna. rw -eqna.
    refine (ht'', (s'; ((typing_sort_move ws ws' eqs wfΓ hA'), (box (conj eq_refl _))))).
    rw -(compare_sort_relevance eqs). exact hrel.
Qed.

Lemma conv_boundary_LetIn {Γ} {na na' : aname} {s s' s2 t t' A A' u u' B B'} :
  eq_binder_annot na na' ->
  compare_sort Σ Conv s s' -> wf_sort Σ s' ->
  lift_typing typing Σ Γ (Judge (Some t) A (Some s) (Some na.(binder_relevance))) ->
  cumulSpec0 typing Σ Γ Conv t t' A ->
  conv_boundary Γ t t' A ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  conv_boundary Γ A A' (tSort s) ->
  cumulSpec0 typing Σ (Γ ,, vdef na s t A) Conv B B' (tSort s2) ->
  conv_boundary (Γ ,, vdef na s t A) B B' (tSort s2) ->
  conv_boundary (Γ ,, vdef na s t A) u u' B ->
  conv_boundary Γ (tLetIn na s t A u B) (tLetIn na' s' t' A' u' B') (B {0 := t}).
Proof using wfΣ gc gcc positivity_stable.
  intros eqna eqs ws' hj ct [ht ht'] cA [hA hA'] cB [hB hB'] [hu hu'].
  destruct (conv_boundary_vdef_cc eqna eqs ws' hj hA' ht' cA ct) as [hcc wf'].
  pose proof (ws := typing_wf_sort wfΣ hA).
  pose proof (wfΓ := typing_wf_local hA).
  pose proof (wfext := typing_wf_local hB).
  (* the subslet that instantiates the let on the LEFT *)
  pose proof (hsl := subslet_def_tip (na := na) (sT := s) ht).
  split; [now eapply type_LetIn|].
  eapply type_Conv with (A := B' {0 := t'}) (s := s2).
  - eapply type_LetIn.
    + destruct hj as [_ (s0 & _ & [[e hrel]])]. cbn in e. subst s0.
      rw /eq_binder_annot in eqna. rw -eqna.
      refine (_, (s'; ((typing_sort_move ws ws' eqs (typing_wf_local hA) hA'),
                       (box (conj eq_refl _))))).
      2:{ rw -(compare_sort_relevance eqs). exact hrel. }
      eapply type_Conv; [exact ht'|exact hA'|exact cA].
    + exact (context_cumulativity_typing hcc wf' hB').
    + refine (context_cumulativity_typing hcc wf' _).
      eapply type_Conv; [exact hu'|exact hB'|exact cB].
  - exact (substitution (Δ := []) hsl hB).
  - eapply cumul_Sym.
    eapply cumul_Trans; [exact (wf_local_closed_context wfΓ)| |].
    + (* the codomain's own conversion, instantiated at [t] *)
      exact (conv_subslet_subst_conv (Ξ := [vdef na s t A]) (s := [t])
               wfΓ wfext hsl cB).
    + (* the SAME codomain, at two related substitutions into two contexts.
         The constructor's entries are the declaration's bodies substituted, so
         the relation is built at that shape and normalised afterwards. *)
      assert (hsl2 : conv_subslet2 (Σ := Σ) Γ [subst0 [] t] [subst0 [] t']
                       [vdef na s t A] [vdef na' s' t' A']).
      { refine (conv_subslet2_def Γ [] [] [] [] na na' s s' A A' t t'
                  (conv_subslet2_nil Γ) _ _ _); rw !subst_empty.
        - exact ht.
        - eapply type_Conv; [exact ht'|exact hA'|exact cA].
        - exact ct. }
      rw !subst_empty in hsl2.
      exact (typing_subst_congr_list2 (Δ := [vdef na s t A])
               (Δ' := [vdef na' s' t' A']) wfΓ wf' hcc hsl2 hB').
Qed.

(* ------------------------------------------------------------------------- *)
(** *** The two fixpoint congruences                                         *)
(*                                                                           *)
(*  [cumul_Fix] and [cumul_CoFix] mirror their typing rules on BOTH           *)
(*  mfixpoints, so each endpoint is its own [type_Fix].  The two conclusion   *)
(*  types differ, being the two definitions' declared types, and              *)
(*  [cumul_mfixpoint] compares exactly those, at the sort the definition      *)
(*  records; [on_def_type] now sorts a definition's type AT that sort, so the *)
(*  [type_Conv] that brings the right endpoint over has its sort to hand.    *)
(* ------------------------------------------------------------------------- *)

(** The declared type of one definition of a well formed mfixpoint, at the sort
    the definition records. *)
Lemma conv_boundary_dtype_sorting {Γ mfix idx decl} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  nth_error mfix idx = Some decl ->
  Σ ;;; Γ |- decl.(dtype) : tSort decl.(dsort).
Proof using Type.
  intros hty hnth.
  eapply nth_error_all in hnth; [|exact hty].
  destruct hnth as [_ (s0 & hdty & [[e _]])]. cbn in hdty, e. subst s0. exact hdty.
Qed.

Lemma conv_boundary_Fix {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ mfix mfix' ->
  All (fun ob => (Σ ;;; Γ |- ob_lambda ob : ob_pi ob) × (Σ ;;; Γ |- ob_pi ob : tSort (ob_pi_sort ob))) (guard_obligations Σ mfix) ->
  All (fun ob => (Σ ;;; Γ |- ob_lambda ob : ob_pi ob) × (Σ ;;; Γ |- ob_pi ob : tSort (ob_pi_sort ob))) (guard_obligations Σ mfix') ->
  conv_boundary Γ (tFix mfix idx) (tFix mfix' idx) decl.(dtype).
Proof using wfΣ gc.
  intros hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 hwf1 hwf2 hmf hob1 hob2.
  split; [now eapply type_Fix|].
  destruct (All2_nth_error_Some _ _ hmf hnth) as [decl' [hnth' hd]].
  eapply type_Conv with (A := decl'.(dtype)) (s := decl.(dsort)).
  - now eapply type_Fix.
  - exact (conv_boundary_dtype_sorting hty1 hnth).
  - eapply cumul_Sym. exact hd.1.
Qed.

Lemma conv_boundary_CoFix {Γ mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
    (compare_sort Σ Conv) Γ mfix mfix' ->
  conv_boundary Γ (tCoFix mfix idx) (tCoFix mfix' idx) decl.(dtype).
Proof using wfΣ gc.
  intros hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 hwf1 hwf2 hmf.
  split; [now eapply type_CoFix|].
  destruct (All2_nth_error_Some _ _ hmf hnth) as [decl' [hnth' hd]].
  eapply type_Conv with (A := decl'.(dtype)) (s := decl.(dsort)).
  - now eapply type_CoFix.
  - exact (conv_boundary_dtype_sorting hty1 hnth).
  - eapply cumul_Sym. exact hd.1.
Qed.

End ConversionBoundary.

End AbstractPositivity.

Set Default Goal Selector "!".
