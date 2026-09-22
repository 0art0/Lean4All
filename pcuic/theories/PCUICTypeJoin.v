(* Distributed under the terms of the MIT license. *)
(** Uniqueness of types through conversion chains. First relate two types of
   the same term with [type_join]; conversion presuppositions then extend the
   result to types of convertible terms. Longer notes:
   [proof-commentary.md#pcuictypejoin]. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalInjectivity.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
     PCUICLiftSubst
     PCUICUnivSubst PCUICEquality PCUICCumulativitySpec PCUICTyping
     PCUICGlobalEnv PCUICCumulTypingCore
     PCUICConvCheck PCUICConvCheckSubst PCUICWeakHead PCUICConvStatements
     PCUICSortRelevance
     PCUICTypeShape PCUICWhnfTypeShape PCUICNormalComplete PCUICIndSpine
     PCUICTelescopeChain PCUICWfUniverses PCUICValidity PCUICValidityFull
     PCUICValidityProj PCUICProjTypeValid PCUICSubstCongr PCUICChainProdInj
     PCUICCasePredicate PCUICSigmaCalculus
     PCUICClosedTyp PCUICValidityCase PCUICWeakeningEnvTyp
     PCUICInjectivity PCUICRelevanceUnique.

From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(** Any two types of one term are chain-related. *)
Definition type_join {cf} (Σ : global_env_ext) : Type :=
  forall Γ t A B,
    typing Σ Γ t A -> typing Σ Γ t B -> Chain Σ Γ A B.

(** Retyping a term comparison needs only a path between its types. Each
    edge is used at its own sort; there is no need to collapse the path or
    establish a comparison between the sorts of adjacent edges. *)
Lemma conversion_retype_of_join {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} (gaps : CumulTypingStatement Σ) (hJoin : type_join Σ)
    Γ pb t u A C :
  typing Σ Γ t A -> cumulSpec0 typing Σ Γ pb t u C ->
  cumulSpec0 typing Σ Γ pb t u A.
Proof.
  intros ht hc.
  pose proof (htC := (gaps _ _ _ _ _ hc).1).
  exact (conversion_along_cumul_path _ _ _ _ _ _
    (chain_to_typed_cumul_path gaps _ _ _ (hJoin Γ t C A htC ht)) hc).
Qed.

(* ========================================================================== *)
(** * 1. The types one SHAPE can receive                                      *)
(*                                                                            *)
(*  Every subject shape but a [type_Cumul] chain determines the rule that     *)
(*  concluded at it, so the types a term receives are the base type that rule *)
(*  builds, chained.  One four-line induction per shape, in the style of      *)
(*  [PCUICSortRelevance.sort_typing_chain]: every other rule has a subject of *)
(*  a different shape, and [type_Cumul] is one [chain_snoc].                  *)
(* ========================================================================== *)

(** The declarations are determined by the name, so these three bases are. *)
Lemma const_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  wf Σ ->
  forall cst0 ui0 decl0, t = tConst cst0 ui0 -> declared_constant Σ cst0 decl0 ->
  Chain Σ Γ decl0.(cst_type)@[ui0] T.
Proof.
  induction H; intros wf0 cst0 ui0 decl0 Eq hd; try discriminate.
  - noconf Eq.
    assert (e : decl0 = decl).
    { unshelve eapply declared_constant_to_gen in hd; tea.
      unshelve eapply declared_constant_to_gen in d; tea.
      eapply declared_constant_inj; eassumption. }
    subst decl0. apply chain_nil.
  - eapply chain_snoc; [exact (IHtyping1 wf0 cst0 ui0 decl0 Eq hd)|].
    eexists. eassumption.
Qed.

Lemma ind_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  wf Σ ->
  forall ind0 ui0 mdecl0 idecl0, t = tInd ind0 ui0 ->
  declared_inductive Σ ind0 mdecl0 idecl0 ->
  Chain Σ Γ idecl0.(ind_type)@[ui0] T.
Proof.
  induction H; intros wf0 ind0 ui0 mdecl0 idecl0 Eq hd; try discriminate.
  - noconf Eq.
    assert (e : (mdecl0, idecl0) = (mdecl, idecl)).
    { unshelve eapply declared_inductive_to_gen in hd; tea.
      unshelve eapply declared_inductive_to_gen in d; tea.
      destruct (declared_inductive_inj hd d) as [-> ->]. reflexivity. }
    noconf e. apply chain_nil.
  - eapply chain_snoc; [exact (IHtyping1 wf0 ind0 ui0 mdecl0 idecl0 Eq hd)|].
    eexists. eassumption.
Qed.

Lemma construct_typing_chain {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  wf Σ ->
  forall ind0 i0 ui0 mdecl0 idecl0 cdecl0, t = tConstruct ind0 i0 ui0 ->
  declared_constructor Σ (ind0, i0) mdecl0 idecl0 cdecl0 ->
  Chain Σ Γ (type_of_constructor mdecl0 cdecl0 (ind0, i0) ui0) T.
Proof.
  induction H; intros wf0 ind0 i0 ui0 mdecl0 idecl0 cdecl0 Eq hd;
    try discriminate.
  - noconf Eq.
    assert (e : (mdecl0, idecl0, cdecl0) = (mdecl, idecl, cdecl)).
    { unshelve eapply declared_constructor_to_gen in hd; tea.
      unshelve eapply declared_constructor_to_gen in d; tea.
      destruct (declared_constructor_inj hd d) as [-> [-> ->]].
      reflexivity. }
    noconf e. apply chain_nil.
  - eapply chain_snoc;
      [exact (IHtyping1 wf0 ind0 i0 ui0 mdecl0 idecl0 cdecl0 Eq hd)|].
    eexists. eassumption.
Qed.

(** [nth_error] determines the definition. *)
Lemma fix_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall mfix0 idx0 decl0, t = tFix mfix0 idx0 ->
  nth_error mfix0 idx0 = Some decl0 ->
  Chain Σ Γ decl0.(dtype) T.
Proof.
  induction H; intros mfix0 idx0 decl0 Eq hnth; try discriminate.
  - noconf Eq.
    assert (edcl : Some decl0 = Some decl) by (rw -hnth; eassumption).
    noconf edcl. apply chain_nil.
  - eapply chain_snoc; [exact (IHtyping1 mfix0 idx0 decl0 Eq hnth)|].
    eexists. eassumption.
Qed.

Lemma cofix_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall mfix0 idx0 decl0, t = tCoFix mfix0 idx0 ->
  nth_error mfix0 idx0 = Some decl0 ->
  Chain Σ Γ decl0.(dtype) T.
Proof.
  induction H; intros mfix0 idx0 decl0 Eq hnth; try discriminate.
  - noconf Eq.
    assert (edcl : Some decl0 = Some decl) by (rw -hnth; eassumption).
    noconf edcl. apply chain_nil.
  - eapply chain_snoc; [exact (IHtyping1 mfix0 idx0 decl0 Eq hnth)|].
    eexists. eassumption.
Qed.

(** The five shapes whose base type depends on the premises the derivation
    chose.  Each reports the premises, so that the main induction can compare
    two choices. *)
Lemma prod_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall na A B, t = tProd na A B ->
  ∑ s1 s2, lift_typing typing Σ Γ (j_vass_s na A s1)
           × (Σ ;;; Γ ,, vass na A |- B : tSort s2)
           × Chain Σ Γ (tSort (Sort.sort_of_product s1 s2)) T.
Proof.
  induction H; intros na0 A0 B0 Eq; try discriminate.
  - noconf Eq. eexists _, _. split; [eassumption|]. split; [eassumption|].
    apply chain_nil.
  - destruct (IHtyping1 na0 A0 B0 Eq) as (s1 & s2 & hj & hB & ch).
    exists s1, s2. split; [exact hj|]. split; [exact hB|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

Lemma lambda_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall na A b, t = tLambda na A b ->
  ∑ B, lift_typing typing Σ Γ (j_vass na A)
       × (Σ ;;; Γ ,, vass na A |- b : B) × Chain Σ Γ (tProd na A B) T.
Proof.
  induction H; intros na0 A0 b0 Eq; try discriminate.
  - noconf Eq. eexists. split; [eassumption|]. split; [eassumption|].
    apply chain_nil.
  - destruct (IHtyping1 na0 A0 b0 Eq) as (B0 & hj & hb & ch).
    exists B0. split; [exact hj|]. split; [exact hb|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

Lemma letin_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall na b B u, t = tLetIn na b B u ->
  ∑ A, lift_typing typing Σ Γ (j_vdef na b B)
       × (Σ ;;; Γ ,, vdef na b B |- u : A) × Chain Σ Γ (tLetIn na b B A) T.
Proof.
  induction H; intros na0 b0 B0 u0 Eq; try discriminate.
  - noconf Eq. eexists. split; [eassumption|]. split; [eassumption|].
    apply chain_nil.
  - destruct (IHtyping1 na0 b0 B0 u0 Eq) as (A0 & hj & hu & ch).
    exists A0. split; [exact hj|]. split; [exact hu|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

Lemma app_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall f a, t = tApp f a ->
  ∑ na A B s, (Σ ;;; Γ |- tProd na A B : tSort s)
              × (Σ ;;; Γ |- f : tProd na A B)
              × (Σ ;;; Γ |- a : A)
              × Chain Σ Γ (B {0 := a}) T.
Proof.
  induction H; intros fn0 ag0 Eq; try discriminate.
  - noconf Eq. eexists _, _, _, _. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. apply chain_nil.
  - destruct (IHtyping1 fn0 ag0 Eq) as (na0 & A0 & B0 & s0 & hP & hf & ha & ch).
    exists na0, A0, B0, s0. split; [exact hP|]. split; [exact hf|].
    split; [exact ha|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

Lemma proj_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall pr c, t = tProj pr c ->
  ∑ ui mdecl idecl cdecl pdecl args,
    declared_projection Σ pr mdecl idecl cdecl pdecl
    × (Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) ui) args)
    × (#|args| = ind_npars mdecl)
    × Chain Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[ui]) T.
Proof.
  induction H; intros pr0 scr0 Eq; try discriminate.
  - noconf Eq. eexists _, _, _, _, _, _.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    apply chain_nil.
  - destruct (IHtyping1 pr0 scr0 Eq)
      as (ui0 & md & id & cd & pd & args0 & hdecl & hc & hlen & ch).
    exists ui0, md, id, cd, pd, args0.
    split; [exact hdecl|]. split; [exact hc|]. split; [exact hlen|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

Lemma case_typing_chain {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall ci p c brs, t = tCase ci p c brs ->
  ∑ indices ps mdecl idecl,
    declared_inductive Σ ci.(ci_ind) mdecl idecl
    × case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
        mdecl idecl indices (case_predicate_context ci.(ci_ind) mdecl idecl p)
    × (Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p
         |- p.(preturn) : tSort ps)
    × (Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst))
                        (p.(pparams) ++ indices))
    × Chain Σ Γ
        (mkApps (it_mkLambda_or_LetIn
                   (case_predicate_context ci.(ci_ind) mdecl idecl p)
                   p.(preturn)) (indices ++ [c])) T.
Proof.
  induction H; intros ci0 pd0 scr0 brs0 Eq; try discriminate.
  - noconf Eq. eexists _, _, _, _.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [eassumption|]. apply chain_nil.
  - destruct (IHtyping1 ci0 pd0 scr0 brs0 Eq)
      as (indices0 & ps0 & md & id & hdecl & hside & hret & hc & ch).
    exists indices0, ps0, md, id. split; [exact hdecl|]. split; [exact hside|].
    split; [exact hret|]. split; [exact hc|].
    eapply chain_snoc; [exact ch|]. eexists. eassumption.
Qed.

(** The declaration a derivation used, which the shape does not name. *)
Lemma const_typing_decl {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall cst0 ui0, t = tConst cst0 ui0 -> ∑ decl0, declared_constant Σ cst0 decl0.
Proof.
  induction H; intros cst0 ui0 Eq; try discriminate.
  - noconf Eq. eexists. eassumption.
  - exact (IHtyping1 cst0 ui0 Eq).
Qed.

Lemma ind_typing_decl {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall ind0 ui0, t = tInd ind0 ui0 ->
  ∑ mdecl0 idecl0, declared_inductive Σ ind0 mdecl0 idecl0.
Proof.
  induction H; intros ind0 ui0 Eq; try discriminate.
  - noconf Eq. eexists _, _. eassumption.
  - exact (IHtyping1 ind0 ui0 Eq).
Qed.

Lemma construct_typing_decl {cf} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall ind0 i0 ui0, t = tConstruct ind0 i0 ui0 ->
  ∑ mdecl0 idecl0 cdecl0, declared_constructor Σ (ind0, i0) mdecl0 idecl0 cdecl0.
Proof.
  induction H; intros ind0 i0 ui0 Eq; try discriminate.
  - noconf Eq. eexists _, _, _. eassumption.
  - exact (IHtyping1 ind0 i0 ui0 Eq).
Qed.

Lemma fix_typing_decl {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall mfix0 idx0, t = tFix mfix0 idx0 ->
  ∑ decl0, nth_error mfix0 idx0 = Some decl0.
Proof.
  induction H; intros mfix0 idx0 Eq; try discriminate.
  - noconf Eq. eexists. eassumption.
  - exact (IHtyping1 mfix0 idx0 Eq).
Qed.

Lemma cofix_typing_decl {cf} {Σ : global_env_ext} {Γ t T} (H : Σ ;;; Γ |- t : T) :
  forall mfix0 idx0, t = tCoFix mfix0 idx0 ->
  ∑ decl0, nth_error mfix0 idx0 = Some decl0.
Proof.
  induction H; intros mfix0 idx0 Eq; try discriminate.
  - noconf Eq. eexists. eassumption.
  - exact (IHtyping1 mfix0 idx0 Eq).
Qed.

(** The three shapes no rule concludes at. *)
Lemma no_typing_tVar' {cf} {Σ : global_env_ext} {Γ i T} :
  Σ ;;; Γ |- tVar i : T -> False.
Proof. intro H. depind H. now apply IHtyping1. Qed.

Lemma no_typing_tEvar' {cf} {Σ : global_env_ext} {Γ n l T} :
  Σ ;;; Γ |- tEvar n l : T -> False.
Proof. intro H. depind H. now apply IHtyping1. Qed.

Lemma no_typing_tPrim' {cf} {Σ : global_env_ext} {Γ p T} :
  Σ ;;; Γ |- tPrim p : T -> False.
Proof. intro H. depind H. now apply IHtyping1. Qed.

(* ========================================================================== *)
(** * 2. The three congruences the binder shapes need                         *)
(* ========================================================================== *)

(** The sort of a product is a congruence for [compare_sort] at [Conv]. *)
Lemma compare_sort_product_mon {cf} (Σ : global_env_ext) {s1 s1' s2 s2'} :
  compare_sort Σ Conv s1 s1' -> compare_sort Σ Conv s2 s2' ->
  compare_sort Σ Conv (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2').
Proof.
  intros h1 h2.
  destruct s2 as [|u2], s2' as [|u2']; cbn in *; try absurd; auto.
  destruct s1 as [|u1], s1' as [|u1']; cbn in *; try absurd; auto.
  now apply proper_univ_sup_eq_univ.
Qed.

(** A chain under a [tProd] binder, and under a [tLetIn] one. *)
Definition lambda_type_congr {cf} (Σ : global_env_ext) : Type :=
  forall Γ na A B B',
    lift_typing typing Σ Γ (j_vass na A) ->
    Chain Σ (Γ ,, vass na A) B B' ->
    Chain Σ Γ (tProd na A B) (tProd na A B').

Definition letin_type_congr {cf} (Σ : global_env_ext) : Type :=
  forall Γ na b B A A',
    lift_typing typing Σ Γ (j_vdef na b B) ->
    Chain Σ (Γ ,, vdef na b B) A A' ->
    Chain Σ Γ (tLetIn na b B A) (tLetIn na b B A').

(** Case and projection result types depend on the scrutinee's inductive
   spine. Relate those spines at a single sort, then transport through the
   predicate telescope or projection substitution. *)
Definition case_type_join {cf} (Σ : global_env_ext) : Type :=
  forall Γ ci p c mdecl idecl indices indices' ps,
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps
      mdecl idecl indices (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
    Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p
      |- p.(preturn) : tSort ps ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst))
                     (p.(pparams) ++ indices) ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst))
                     (p.(pparams) ++ indices') ->
    (∑ S, Σ ;;; Γ
            ⊢ mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)
           ≤S[Conv] mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices')
            : tSort S) ->
    let ptm := it_mkLambda_or_LetIn
                 (case_predicate_context ci.(ci_ind) mdecl idecl p)
                 p.(preturn) in
    Chain Σ Γ (mkApps ptm (indices ++ [c])) (mkApps ptm (indices' ++ [c])).

Definition proj_type_join {cf} (Σ : global_env_ext) : Type :=
  forall Γ pr c mdecl idecl cdecl pdecl ui args ui' args',
    declared_projection Σ pr mdecl idecl cdecl pdecl ->
    Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) ui) args ->
    Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) ui') args' ->
    #|args| = ind_npars mdecl -> #|args'| = ind_npars mdecl ->
    (∑ S, Σ ;;; Γ ⊢ mkApps (tInd pr.(proj_ind) ui) args
                 ≤S[Conv] mkApps (tInd pr.(proj_ind) ui') args' : tSort S) ->
    Chain Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[ui])
              (subst0 (c :: List.rev args') pdecl.(proj_type)@[ui']).

(** Separate the chain and inductive-injectivity interfaces so type agreement
   can use either weak-head presentation. Legacy instances follow below;
   active instances are in [PCUICDeepTypeJoin]. *)
Definition ind_type_inj {cf} (Σ : global_env_ext) : Type :=
  forall Γ i u u' args args' s s' S,
    Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
    Σ ;;; Γ |- mkApps (tInd i u') args' : tSort s' ->
    Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤S[Conv] mkApps (tInd i u') args' : tSort S ->
    ∑ mdecl idecl sA, declared_inductive Σ i mdecl idecl
      × cmp_universe_instance (compare_universe Σ Conv) u u'
      × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ) Γ
          (idecl.(ind_type)@[u]) args args' (tSort sA).

(** A chain between two sorts is a [compare_sort]. *)
Definition chain_sort_compare {cf} (Σ : global_env_ext) : Type :=
  forall Γ a b, Chain Σ Γ (tSort a) (tSort b) -> compare_sort Σ Conv a b.

(** A chain out of a typed applied inductive collapses to one conversion. *)
Definition ind_chain_collapse_stmt {cf} (Σ : global_env_ext) : Type :=
  forall Γ ind mdecl idecl u args Y s,
    declared_inductive Σ ind mdecl idecl ->
    Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s ->
    Chain Σ Γ (mkApps (tInd ind u) args) Y ->
    ∑ S, Σ ;;; Γ ⊢ mkApps (tInd ind u) args ≤S[Conv] Y : tSort S.

(* Collapse an inductive-type chain by normalizing each node to the same
   inductive head. Its declared sort aligns the step indices without first
   assuming general uniqueness of types. *)

Section IndChainCollapse.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hDeep : DeepTypeCtorInjStatement Σ).
Let hInj : TypeCtorInjStatement Σ := type_ctor_inj_of_deep hDeep.
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : CumulTypingStatement Σ).

(** A weak head reduction of a TYPE is a chain: (O2) turns each step into a
    conversion at the sort, and the sort survives the step. *)
Lemma whred_chain {Γ X Y s} :
  Σ ;;; Γ |- X : tSort s -> whred (Σ := Σ) Γ X Y -> Chain Σ Γ X Y.
Proof using wfΣ hO2 gaps.
  intros hX r. revert s hX. induction r as [X|X X' Y st r ih]; intros s hX.
  - apply chain_nil.
  - pose proof (hc := hO2 Γ X X' (tSort s) hX st).
    pose proof (hX' := snd (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ hc)).
    eapply chain_cons; [exists s; exact hc|exact (ih s hX')].
Qed.

(** Subject reduction along a weak head reduction, (O2) read the other way. *)
Lemma whred_subject {Γ t t' T} :
  Σ ;;; Γ |- t : T -> whred (Σ := Σ) Γ t t' -> Σ ;;; Γ |- t' : T.
Proof using wfΣ hO2 gaps.
  intros ht r. revert T ht. induction r as [t|t v u st r ih]; intros T ht;
    [exact ht|].
  exact (ih T (snd (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _
                      (hO2 Γ t v T ht st)))).
Qed.

(** Every sort an applied inductive inhabits is chain-related to the one its
    declaration announces. *)
Lemma ind_app_sort_chain {Γ ind u args mdecl idecl s} :
  declared_inductive Σ ind mdecl idecl ->
  Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s ->
  Chain Σ Γ (tSort (idecl.(ind_sort)@[u])) (tSort s).
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros decli hs.
  pose proof (hiat := typing_ind_app_type hs ind u args eq_refl).
  destruct (ind_app_arity_spine_chain_from_telescope
              (Σ := Σ) (telescope_chain_app_of_inj hTest hDeep hO2 hWhnf gaps)
              Γ ind u args (tSort s) mdecl idecl decli hiat) as (T' & sp & ch).
  pose proof (harity := ind_type_arity (Σ := Σ) (u := u) decli).
  pose proof sp as sp'. rw harity in sp'.
  destruct (arity_spine_sort (Σ := Σ) _ sp') as [Δ' eT']. subst T'.
  destruct (ind_app_type_args (Σ := Σ) decli hiat) as [cu _].
  pose proof (hX := type_arity_spine (Σ := Σ)
                      (type_Ind Σ Γ ind u mdecl idecl (typing_wf_local hs)
                         decli cu) sp).
  destruct (Nat.eq_dec (context_assumptions Δ') 0) as [h0|hne].
  2:{ exfalso.
      destruct (whred_telescope_assumption (Σ := Σ) (Γ := Γ) #|Δ'| Δ'
                  ((ind_sort idecl)@[u]) (le_n _) hne) as (nb & Ab & Bb & r).
      pose proof (e := chain_shape hTest hDeep hO2 hWhnf gaps ch _ _
                         r (whnf_tProd Σ Γ nb Ab Bb)
                         (whred_refl Γ (tSort s)) (whnf_tSort Σ Γ s)).
      cbn in e. discriminate e. }
  pose proof (r := whred_telescope_no_assumptions (Σ := Σ) (Γ := Γ) #|Δ'| Δ'
                     ((ind_sort idecl)@[u]) (le_n _) h0).
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hX)
    as (_ & sT & hT & _). cbn in hT.
  exact (chain_trans (chain_sym (whred_chain hT r)) ch).
Qed.

Corollary ind_app_sorts_chain {Γ ind u args mdecl idecl s s'} :
  declared_inductive Σ ind mdecl idecl ->
  Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s ->
  Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s' ->
  Chain Σ Γ (tSort s) (tSort s').
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros decli h h'.
  exact (chain_trans (chain_sym (ind_app_sort_chain decli h))
                     (ind_app_sort_chain decli h')).
Qed.

(** Property 1 sends an applied inductive to an applied inductive of the same
    declaration: the other three agreements are refuted by the shape. *)
Lemma agree_ind_right {Γ ind u args Y} :
  type_ctor_agree Σ Γ Conv (mkApps (tInd ind u) args) Y ->
  ∑ u' args', Y = mkApps (tInd ind u') args'.
Proof using Type.
  intro ag. destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  - destruct H as (s0 & s0' & e1 & _). exfalso.
    exact (tSort_not_mkApps_tInd (eq_sym e1)).
  - destruct H as (na0 & na0' & a0 & a0' & b0 & b0' & e1 & _).
    exfalso. exact (tProd_not_mkApps_tInd (eq_sym e1)).
  - destruct H as (i0 & u0 & u0' & args0 & args0' & e1 & e2 & _).
    destruct (mkApps_nApp_inj (tInd ind u) (tInd i0 u0) args args0 eq_refl e1)
      as [ei ea].
    noconf ei. exists u0', args0'. exact e2.
  - destruct H as [hne _]. exfalso. exact (whne_tInd_False hne).
Qed.

(** The collapse.  [X] is required only to weak head reduce to an applied
    inductive, so the induction can carry it to the next node. *)
Lemma ind_chain_collapse {Γ ind mdecl idecl}
  (decli : declared_inductive Σ ind mdecl idecl) {X Y} (ch : Chain Σ Γ X Y) :
  forall sX u args,
    Σ ;;; Γ |- X : tSort sX ->
    whred (Σ := Σ) Γ X (mkApps (tInd ind u) args) ->
    ∑ S, Σ ;;; Γ ⊢ X ≤S[Conv] Y : tSort S.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  induction ch as [X|X Z Y [S1 st] ch IH];
    intros sX u args hX rX.
  - exists sX. exact (cumul_Refl typing Σ Γ Conv X (tSort sX) hX).
  - destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv X Z (tSort S1) st) as [_ hZ1].
    destruct (conv_agree_of hDeep hO2 hWhnf gaps st)
      as (X' & Z' & rX' & wX' & rZ & wZ & ag).
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest) rX' wX'
                       rX (whnf_tInd Σ Γ ind u args)).
    subst X'.
    destruct (agree_ind_right ag) as (u' & args' & ->).
    destruct (IH S1 u' args' hZ1 rZ) as [S2 hZY].
    destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv Z Y (tSort S2) hZY)
      as [hZ2 _].
    pose proof (hZ'1 := whred_subject hZ1 rZ).
    pose proof (hZ'2 := whred_subject hZ2 rZ).
    pose proof (cs := sort_chain_leq_of_inj hTest hDeep hO2 hWhnf gaps Γ S1 S2
                        (chain_sort_chain
                           (ind_app_sorts_chain decli hZ'1 hZ'2))).
    assert (hS2 : Σ ;;; Γ |- tSort S2 : tSort (Sort.super S2))
      by exact (type_Sort Σ Γ S2 (typing_wf_local hX)
                  (typing_wf_sort wfΣ hZ'2)).
    pose proof (st2 := cumul_Cumul typing Σ Γ Conv X Z (tSort S1) (tSort S2)
                         (Sort.super S2) st hS2
                         (cumul_Sort typing Σ Γ Conv S1 S2
                            (typing_wf_local hX) (typing_wf_sort wfΣ hZ'1)
                            (typing_wf_sort wfΣ hZ'2) cs)).
    exists S2.
    exact (cumul_Trans typing Σ Γ Conv X Z Y (tSort S2)
             (wf_local_closed_context (typing_wf_local hX)) st2 hZY).
Qed.

End IndChainCollapse.


(* ========================================================================== *)
(** * 4. The two binder congruences                                           *)
(* ========================================================================== *)

(** Under a [tProd] binder the chain lifts step by step: [cumul_Prod] takes
    the domain at reflexivity and the step at the codomain, and its conclusion
    is already at a sort. *)
Theorem lambda_type_congr_of {cf} {Σ : global_env_ext} : lambda_type_congr Σ.
Proof.
  intros Γ na A B B' hj ch.
  pose proof (hjs := lift_sorting_extract hj).
  pose proof (hA := unlift_TypUniv hjs).
  induction ch as [X|X Y Z [s2 st] ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH].
    exists (Sort.sort_of_product hj.2.π1 s2).
    exact (cumul_Prod typing Σ Γ Conv na na A A X Y hj.2.π1 s2
             eq_refl hjs (cumul_Refl typing Σ Γ Conv A _ hA) st).
Qed.

(** Under a [tLetIn] binder the same lifting needs one extra move.
    [cumul_LetIn] concludes at [tLetIn na b B codom], which is not a sort, so
    each step is re-indexed by [cumul_zeta]: a let whose body is a sort
    contracts to that sort. *)
Theorem letin_type_congr_of {cf} {Σ : global_env_ext} {wfΣ : wf Σ}
  (gaps : CumulTypingStatement Σ) : letin_type_congr Σ.
Proof.
  intros Γ na b B A A' hj ch.
  pose proof (hjs := lift_sorting_extract hj).
  pose proof (hB := unlift_TypUniv hjs).
  pose proof (hb := hjs.1).
  induction ch as [X|X Y Z [sA st] ch IH].
  1: apply chain_nil.
  eapply chain_cons; [|exact IH]. exists sA.
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ Conv _ _ _ st) as [hX _].
  pose proof (wfΓb := typing_wf_local hX).
  pose proof (wfsA := typing_wf_sort wfΣ hX).
  assert (hs1 : Σ ;;; Γ ,, vdef na b B |- tSort sA : tSort (Sort.super sA))
    by exact (type_Sort Σ _ sA wfΓb wfsA).
  assert (hs2 : Σ ;;; Γ ,, vdef na b B
                |- tSort (Sort.super sA) : tSort (Sort.super (Sort.super sA)))
    by exact (type_Sort Σ _ _ wfΓb (wf_sort_super wfsA)).
  cbn in hb.
  pose proof (hzeta := cumul_zeta typing Σ Γ Conv na B (tSort sA) b
                         (tSort (Sort.super sA)) (Sort.super (Sort.super sA))
                         hj hs1 hs2).
  cbn in hzeta.
  refine (cumul_Cumul typing Σ Γ Conv _ _ (tLetIn na b B (tSort sA))
            (tSort sA) (Sort.super sA) _ _ hzeta).
  2: exact (type_Sort Σ Γ sA (typing_wf_local hb) wfsA).
  refine (cumul_LetIn typing Σ Γ Conv na na b b B B (tSort sA) hj.2.π1
            (Sort.super sA) X Y eq_refl hjs _ _ hs1 st).
  1: exact (cumul_Refl typing Σ Γ Conv b B hb).
  exact (cumul_Refl typing Σ Γ Conv B _ hB).
Qed.

(* ========================================================================== *)
(** * 5. The projection residue                                               *)
(* ========================================================================== *)

(** The standing let-free restriction on a declared parameter telescope, the
    same one Conversion/PCUICChainProdInj.v carries: [conv_spine] consumes one
    argument per binder and cannot walk past a let. *)
Definition ind_params_let_free {cf} (Σ : global_env_ext) : Type :=
  forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    assumption_context mdecl.(ind_params).

Section ProjJoin.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hIndInj : ind_type_inj Σ).
Context (gaps : CumulTypingStatement Σ).

(** [proj_type_join].  A projection reads its conclusion type off the
    scrutinee's type, so two derivations read a universe instance and a
    parameter spine each.  Property 1 relates both: [tca_Ind] carries the
    instance comparison and a [conv_spine] between the two spines, walked
    against the declared arity.  A record has no indices, so the arity IS the
    parameter telescope, and [conv_spine_conv_subslet] turns the spine into a
    [conv_subslet] over it.  The scrutinee completes that substitution for the
    whole projection context, exactly as [projection_subslet] completes the
    plain one, and [decl_term_conv_subst] then moves the declared projection
    type along both at once. *)
Theorem proj_type_join_of (hpars : ind_params_let_free Σ) : proj_type_join Σ.
Proof.
  intros Γ pr c mdecl idecl cdecl pdecl ui args ui' args' declp hc1 hc2
         hlen1 hlen2 [S hconv].
  pose proof (decli := declp.p1.p1).
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc1)
    as (_ & s1 & hs1 & _). cbn in hs1.
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc2)
    as (_ & s2 & hs2 & _). cbn in hs2.
  destruct (hIndInj Γ _ _ _ _ _ s1 s2 S hs1 hs2 hconv)
    as (md0 & id0 & sA & decli0 & hcmp & sp).
  assert (edecl : (md0, id0) = (mdecl, idecl)).
  { unshelve eapply declared_inductive_to_gen in decli0; tea.
    unshelve eapply declared_inductive_to_gen in decli; tea.
    destruct (declared_inductive_inj decli0 decli) as [-> ->]. reflexivity. }
  noconf edecl.
  pose proof (harity := ind_type_arity (Σ := Σ) (u := ui) decli).
  rw harity in sp.
  (* a record has no indices, so the arity is the parameter telescope *)
  destruct (on_declared_projection declp) as [[_ hctors] [[[_ onps] _] _]].
  pose proof (hidx := on_projs_noidx _ _ _ _ _ _ onps).
  destruct (ind_indices idecl) as [|di dl] eqn:eidx; [|discriminate hidx].
  rw /app_context /= in sp harity.
  pose proof (wfΓ := typing_wf_local hc1).
  unshelve epose proof (look := declared_inductive_to_gen (wfΣ := wfΣ) decli); tea.
  destruct look as [look _].
  pose proof (oi := on_declared_minductive wfΣ decli.p1).
  pose proof (wfpars := onParams oi).
  pose proof (hassp := hpars _ _ _ decli).
  pose proof (cu := (ind_app_type_args (Σ := Σ) decli
                       (typing_ind_app_type hs1 _ _ _ eq_refl)).1).
  pose proof (cu' := (ind_app_type_args (Σ := Σ) decli
                        (typing_ind_app_type hs2 _ _ _ eq_refl)).1).
  assert (wfPu0 : wf_local Σ ((ind_params mdecl)@[ui])).
  { exact (PCUICUnivSubstitutionTyp.wf_local_subst_instance_decl Σ
             (ind_params mdecl) _ (InductiveDecl mdecl) ui wfΣ look wfpars cu). }
  assert (wfPu : wf_local Σ (Γ ,,, (ind_params mdecl)@[ui]))
    by exact (wf_local_weaken wfΓ wfPu0).
  assert (hassPu : assumption_context ((ind_params mdecl)@[ui]))
    by exact (assumption_context_subst_instance _ _ hassp).
  pose proof (hnp := onNpars oi).
  assert (hlenP : #|args| = context_assumptions ((ind_params mdecl)@[ui])).
  { rw context_assumptions_subst_instance hnp. exact hlen1. }
  (* the spine becomes a substitution for the parameters, at both instances *)
  pose proof (hcs := conv_spine_conv_subslet gaps ((ind_params mdecl)@[ui])
                       wfΓ wfPu hassPu hlenP sp).
  pose proof (hrel := conv_ctx_rel_subst_instance (ind_params mdecl)
                        look wfpars cu cu' hcmp wfΓ).
  pose proof (hcs2 := conv_subslet2_of_conv_subslet ((ind_params mdecl)@[ui])
                        ((ind_params mdecl)@[ui']) wfΓ wfPu hassPu hrel hcs).
  pose proof (hpt := declared_projection_type (wfΣ := wfΣ) declp).
  destruct hpt as (_ & sp0 & hT & _). cbn in hT.
  assert (esm : smash_context [] ((ind_params mdecl)@[ui])
                = (ind_params mdecl)@[ui])
    by exact (smash_context_assumption_context _ hassPu []).
  assert (hassPu' : assumption_context ((ind_params mdecl)@[ui']))
    by exact (assumption_context_subst_instance _ _ hassp).
  assert (esm' : smash_context [] ((ind_params mdecl)@[ui'])
                 = (ind_params mdecl)@[ui'])
    by exact (smash_context_assumption_context _ hassPu' []).
  assert (hlenr : #|List.rev args| = #|(ind_params mdecl)@[ui]|).
  { rw List.length_rev. len. rw -(assumption_context_len hassp). len. }
  assert (hlenr' : #|List.rev args'| = #|(ind_params mdecl)@[ui']|).
  { rw List.length_rev. len. rw -(assumption_context_len hassp). len. }
  (* the scrutinee completes it for the whole projection context *)
  assert (hfull : conv_subslet2 (Σ := Σ) Γ (c :: List.rev args)
                    (c :: List.rev args')
                    ((projection_context_gen pr.(proj_ind) mdecl idecl)@[ui])
                    ((projection_context_gen pr.(proj_ind) mdecl idecl)@[ui'])).
  { rw (subst_instance_projection_context_gen cu)
            (subst_instance_projection_context_gen cu').
    rw /projection_context esm esm'.
    apply conv_subslet2_ass; [exact hcs2| | |].
    - rw subst_mkApps /= (map_subst_to_extended_list _ _ hassPu hlenr)
              List.rev_involutive. exact hc1.
    - rw subst_mkApps /= (map_subst_to_extended_list _ _ hassPu' hlenr')
              List.rev_involutive. exact hc2.
    - rw subst_mkApps /= (map_subst_to_extended_list _ _ hassPu hlenr)
              List.rev_involutive.
      exact (cumul_Refl typing Σ Γ Conv c _ hc1). }
  pose proof (hfin := decl_term_conv_subst
                (projection_context_gen pr.(proj_ind) mdecl idecl)
                look (typing_wf_local hT) hT cu cu' hcmp wfΓ hfull).
  cbn in hfin.
  eapply chain_cons; [eexists; exact hfin|apply chain_nil].
Qed.

End ProjJoin.

(* ========================================================================== *)
(** * 6. The match residue                                                    *)
(* ========================================================================== *)

(** The standing let-free restriction on the WHOLE declared arity, parameters
    and indices, which is the form Conversion/PCUICChainProdInj.v carries.  It
    implies [ind_params_let_free]. *)
Definition ind_telescope_let_free {cf} (Σ : global_env_ext) : Type :=
  forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    assumption_context (mdecl.(ind_params) ,,, idecl.(ind_indices)).

Lemma ind_params_let_free_of_telescope {cf} {Σ : global_env_ext} :
  ind_telescope_let_free Σ -> ind_params_let_free Σ.
Proof.
  intros h ind mdecl idecl decli.
  exact (snd (assumption_context_app _ _ (h ind mdecl idecl decli))).
Qed.

Section CaseJoin.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hIndInj : ind_type_inj Σ).
Context (gaps : CumulTypingStatement Σ).

(** [case_type_join].  A match reads its conclusion type off the scrutinee's
    type, so two derivations read an index spine each; the parameters and the
    instance are the predicate's own and are shared.  Property 1 relates the
    two spines by [tca_Ind]'s [conv_spine] over the whole declared arity;
    [conv_spine_conv_subslet] makes it a [conv_subslet] over the parameters
    and indices together, and [conv_subslet_index_split] cuts off the index
    block under the parameter substitution.  The rest is
    [PCUICChainProdInj.branch_spine_subst_of]'s carrying of an index relation
    under the predicate: [case_predicate_spine_subst_split] cuts the predicate
    context at the scrutinee's binder, [conv_arity_spine_of_conv_subslet] walks
    the index block, the scrutinee is related to itself, and
    [cumul_mkApps_conv_arity_spine] applies the predicate to both. *)
Theorem case_type_join_of (htel : ind_telescope_let_free Σ) : case_type_join Σ.
Proof.
  intros Γ ci p c mdecl idecl indices indices' ps decli hside hret hc1 hc2
         [S hconv] ptm.
  pose proof (wfΓ := typing_wf_local hc1).
  destruct (assumption_context_app _ _ (htel _ _ _ decli)) as [hassi hassp].
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc1)
    as (_ & s1 & hs1 & _). cbn in hs1.
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc2)
    as (_ & s2 & hs2 & _). cbn in hs2.
  destruct (hIndInj Γ _ _ _ _ _ s1 s2 S hs1 hs2 hconv)
    as (md0 & id0 & sA & decli0 & hcmp & sp).
  assert (edecl : (md0, id0) = (mdecl, idecl)).
  { unshelve eapply declared_inductive_to_gen in decli0; tea.
    unshelve eapply declared_inductive_to_gen in decli; tea.
    destruct (declared_inductive_inj decli0 decli) as [-> ->]. reflexivity. }
  noconf edecl.
  rw (ind_type_arity (Σ := Σ) decli) in sp.
  clear hcmp decli0.
  (* the spine, as a substitution for the whole arity *)
  pose proof hside as hside0.
  destruct hside0 as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel
                      indinst notcofin].
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rw (onNpars (on_declared_inductive decli).1). symmetry.
    exact (proj1 wfpred). }
  unshelve epose proof (look := declared_inductive_to_gen (wfΣ := wfΣ) decli);
    tea.
  destruct look as [look _].
  pose proof (wfΞ := ind_params_indices_wf_local (wfΣ := wfΣ) decli).
  assert (wfall0 : wf_local Σ ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]))
    by exact (PCUICUnivSubstitutionTyp.wf_local_subst_instance_decl Σ _ _
                (InductiveDecl mdecl) _ wfΣ look wfΞ cu).
  assert (wfall : wf_local Σ
                    (Γ ,,, (ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]))
    by exact (wf_local_weaken wfΓ wfall0).
  assert (hassall : assumption_context
                      ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)]))
    by exact (assumption_context_subst_instance _ _ (htel _ _ _ decli)).
  assert (hlenall : #|p.(pparams) ++ indices|
                    = context_assumptions
                        ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])).
  { rw (ctx_inst_length indinst) context_assumptions_rev. reflexivity. }
  pose proof (hcsall := conv_spine_conv_subslet gaps _ wfΓ wfall hassall
                          hlenall sp).
  pose proof (hl := PCUICSubslet.subslet_length (conv_subslet_left hcsall)).
  pose proof (hl' := PCUICSubslet.subslet_length (conv_subslet_right hcsall)).
  rw (assumption_context_len hassp) in hnp.
  assert (hli : #|indices| = #|ind_indices idecl|) by (len in hl; lia).
  assert (hli' : #|indices'| = #|ind_indices idecl|) by (len in hl'; lia).
  (* the index block, under the parameter substitution *)
  pose proof (hidx := conv_subslet_of_conv_subslet2_diag
                (conv_subslet_index_split (ind_params mdecl) (ind_indices idecl)
                   hli hli' hcsall) eq_refl).
  clear sp hconv hs1 hs2 hcsall hl hl' wfall wfall0 hlenall hassall.
  (* the predicate's own spine, cut at the scrutinee's binder *)
  destruct (pred_spine_typed (c := c) wfΓ decli hside hc1 hret)
    as (hptm & htyped & sP & spP).
  destruct (case_predicate_spine_subst_split wfΓ decli hside hc1)
    as (na & ty & Δidx & sind & epred & hcsidx & hsubidx & hidxalpha & hty).
  assert (eexp : expand_lets_ctx (ind_params mdecl) (ind_indices idecl)
                 = ind_indices idecl)
    by exact (expand_lets_ctx_assumption_context _ _ hassp).
  rw eexp in hidxalpha.
  assert (hassP : assumption_context
                    (inst_case_context p.(pparams) p.(puinst) (ind_indices idecl)))
    by exact (assumption_context_subst_ctx _ _ _
                (assumption_context_subst_instance _ _ hassi)).
  assert (hassidx : assumption_context Δidx)
    by exact (assumption_context_alpha (eq_context_upto_names_sym hidxalpha)
                hassP).
  pose proof (hlenidx := PCUICContextSubst.context_subst_assumptions_length hcsidx).
  pose proof (esind := context_subst_assumption_rev hassidx hcsidx).
  rw esind in hty.
  pose proof (spfull := arity_spine_it_mkProd_or_LetIn_sort
                          (typing_wf_sort wfΣ hret) spP).
  rw epred in spfull.
  destruct (arity_spine_split Δidx (tProd na ty (tSort ps)) indices [c]
              (tSort ps) hassidx ltac:(lia) spfull) as (sp1 & sp2).
  cbn in sp1, sp2. rw hty in sp1, sp2.
  pose proof (hconv := conv_subslet_alpha hidx
                         (eq_context_upto_names_sym hidxalpha)).
  assert (hlen1 : #|indices| = context_assumptions Δidx) by lia.
  assert (hlenI1 : #|indices| = #|indices'|) by lia.
  assert (sp1' : arity_spine (Σ := Σ) Γ
                   (it_mkProd_or_LetIn Δidx (tProd na ty (tSort ps)))
                   (indices ++ [])
                   (tProd na (mkApps (tInd ci p.(puinst))
                                (p.(pparams) ++ indices)) (tSort ps)))
    by (rw app_nil_r; exact sp1).
  pose proof (hcas1 := conv_arity_spine_of_conv_subslet (aa := []) Δidx
                         hassidx hlen1 hlenI1 hconv sp1').
  rw !app_nil_r in hcas1.
  (* the scrutinee, related to itself *)
  depelim sp2.
  assert (hcas2 : conv_arity_spine (Σ := Σ) Γ
                    (tProd na (mkApps (tInd ci p.(puinst))
                                 (p.(pparams) ++ indices)) (tSort ps))
                    [c] [c] (tSort ps)).
  { econstructor; [exact t|exact (cumul_Refl typing Σ Γ Conv c _ hc1)|].
    cbn. constructor. }
  pose proof (hcas := conv_arity_spine_app hcas1 hcas2).
  assert (hptm' : Σ ;;; Γ |- ptm
                   : it_mkProd_or_LetIn (Δidx ,, vass na ty) (tSort ps)).
  { rw -epred. exact hptm. }
  pose proof (hfin := cumul_mkApps_conv_arity_spine hcas ptm ptm
                        (cumul_Refl typing Σ Γ Conv ptm _ hptm')).
  eapply chain_cons; [exists ps; exact hfin|apply chain_nil].
Qed.

End CaseJoin.

(* Induct on the subject term and invert both typings. Binders use
   congruence, application uses product-chain injectivity and substitution,
   and case and projection use their spine transports. *)

Section Join.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hSort : chain_sort_compare Σ) (hProd : chain_tProd_inj Σ)
        (hIndC : ind_chain_collapse_stmt Σ) (hIndInj : ind_type_inj Σ).

(** A chain between two sorts is a [compare_sort], by Property 1. *)
Local Lemma chain_sorts_compare {Γ a b} :
  Chain Σ Γ (tSort a) (tSort b) -> compare_sort Σ Conv a b.
Proof using hSort.
  intro ch. exact (hSort Γ a b ch).
Qed.

(** A chain under a binder, substituted at a fixed argument.  The sort index
    is closed, so no step has to be re-indexed. *)
Local Lemma chain_subst0 {Γ na A a X Y} :
  Σ ;;; Γ |- a : A -> Chain Σ (Γ ,, vass na A) X Y ->
  Chain Σ Γ (X {0 := a}) (Y {0 := a}).
Proof using wfΣ gaps.
  intros ha ch. induction ch as [X|X Y Z [s st] ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (cumulSpec0_subst0_sort gaps st
             (cumul_Refl typing Σ Γ Conv a A ha)).
Qed.

Theorem typing_join : type_join Σ.
Proof using wfΣ gaps htel hSort hProd hIndC hIndInj.
  intros Γ0 t. revert Γ0.
  induction t using term_forall_list_ind; intros Γ A B hA hB.
  - (* tRel *)
    destruct (typing_tRel_nth_error hA n eq_refl) as [decl hnth].
    exact (chain_trans (chain_sym (rel_typing_chain hA n decl eq_refl hnth))
                       (rel_typing_chain hB n decl eq_refl hnth)).
  - (* tVar *) exfalso. exact (no_typing_tVar' hA).
  - (* tEvar *) exfalso. exact (no_typing_tEvar' hA).
  - (* tSort *)
    exact (chain_trans (chain_sym (sort_typing_chain hA s eq_refl))
                       (sort_typing_chain hB s eq_refl)).
  - (* tProd *)
    destruct (prod_typing_chain hA _ _ _ eq_refl) as (s1 & s2 & hj1 & hc1 & ch1).
    destruct (prod_typing_chain hB _ _ _ eq_refl) as (s1' & s2' & hj2 & hc2 & ch2).
    pose proof (hd1 := unlift_TypUniv hj1).
    pose proof (hd2 := unlift_TypUniv hj2).
    pose proof (e1 := chain_sorts_compare (IHt1 Γ (tSort s1) (tSort s1') hd1 hd2)).
    pose proof (e2 := chain_sorts_compare
                        (IHt2 _ (tSort s2) (tSort s2') hc1 hc2)).
    refine (chain_trans (chain_sym ch1) (chain_cons _ ch2)).
    exists (Sort.super (Sort.sort_of_product s1' s2')).
    apply cumul_Sort.
    + exact (typing_wf_local hd1).
    + exact (typing_wf_sort wfΣ (type_Prod Σ Γ _ _ _ s1 s2 hj1 hc1)).
    + exact (typing_wf_sort wfΣ (type_Prod Σ Γ _ _ _ s1' s2' hj2 hc2)).
    + exact (compare_sort_product_mon Σ e1 e2).
  - (* tLambda *)
    destruct (lambda_typing_chain hA _ _ _ eq_refl) as (B1 & hj & hb1 & ch1).
    destruct (lambda_typing_chain hB _ _ _ eq_refl) as (B2 & _ & hb2 & ch2).
    refine (chain_trans (chain_sym ch1) (chain_trans _ ch2)).
    exact (lambda_type_congr_of Γ _ _ B1 B2 hj (IHt2 _ B1 B2 hb1 hb2)).
  - (* tLetIn *)
    destruct (letin_typing_chain hA _ _ _ _ eq_refl) as (A1 & hj & hu1 & ch1).
    destruct (letin_typing_chain hB _ _ _ _ eq_refl) as (A2 & _ & hu2 & ch2).
    refine (chain_trans (chain_sym ch1) (chain_trans _ ch2)).
    exact (letin_type_congr_of gaps Γ _ _ _ A1 A2 hj (IHt3 _ A1 A2 hu1 hu2)).
  - (* tApp *)
    destruct (app_typing_chain hA _ _ eq_refl)
      as (na1 & A1 & B1 & s1 & hP1 & hf1 & ha1 & ch1).
    destruct (app_typing_chain hB _ _ eq_refl)
      as (na2 & A2 & B2 & s2 & hP2 & hf2 & ha2 & ch2).
    destruct (hProd Γ
                na1 A1 B1 na2 A2 B2 s1 s2 hP1 hP2 (IHt1 Γ _ _ hf1 hf2))
      as [_ chcod].
    refine (chain_trans (chain_sym ch1) (chain_trans _ ch2)).
    exact (chain_subst0 ha1 chcod).
  - (* tConst *)
    destruct (const_typing_decl hA _ _ eq_refl) as [decl hdecl].
    exact (chain_trans
             (chain_sym (const_typing_chain hA wfΣ _ _ _ eq_refl hdecl))
             (const_typing_chain hB wfΣ _ _ _ eq_refl hdecl)).
  - (* tInd *)
    destruct (ind_typing_decl hA _ _ eq_refl) as (mdecl & idecl & hdecl).
    exact (chain_trans
             (chain_sym (ind_typing_chain hA wfΣ _ _ _ _ eq_refl hdecl))
             (ind_typing_chain hB wfΣ _ _ _ _ eq_refl hdecl)).
  - (* tConstruct *)
    destruct (construct_typing_decl hA _ _ _ eq_refl)
      as (mdecl & idecl & cdecl & hdecl).
    exact (chain_trans
             (chain_sym (construct_typing_chain hA wfΣ _ _ _ _ _ _ eq_refl hdecl))
             (construct_typing_chain hB wfΣ _ _ _ _ _ _ eq_refl hdecl)).
  - (* tCase *)
    destruct (case_typing_chain hA _ _ _ _ eq_refl)
      as (indices1 & ps1 & md1 & id1 & hdecl1 & hside1 & hret1 & hc1 & ch1).
    destruct (case_typing_chain hB _ _ _ _ eq_refl)
      as (indices2 & ps2 & md2 & id2 & hdecl2 & hside2 & hret2 & hc2 & ch2).
    assert (edecl : (md2, id2) = (md1, id1)).
    { unshelve eapply declared_inductive_to_gen in hdecl1; tea.
      unshelve eapply declared_inductive_to_gen in hdecl2; tea.
      destruct (declared_inductive_inj hdecl2 hdecl1) as [-> ->]. reflexivity. }
    noconf edecl.
    refine (chain_trans (chain_sym ch1) (chain_trans _ ch2)).
    destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc1)
      as (_ & sc1 & hsc1 & _). cbn in hsc1.
    exact (case_type_join_of hIndInj gaps htel Γ _ _ _ md1 id1 indices1 indices2 ps1 hdecl1 hside1 hret1 hc1 hc2
             (hIndC Γ _ _ _ _ _ _ sc1 hdecl1 hsc1 (IHt Γ _ _ hc1 hc2))).
  - (* tProj *)
    destruct (proj_typing_chain hA _ _ eq_refl)
      as (ui1 & md1 & id1 & cd1 & pd1 & args1 & hdecl1 & hc1 & hlen1 & ch1).
    destruct (proj_typing_chain hB _ _ eq_refl)
      as (ui2 & md2 & id2 & cd2 & pd2 & args2 & hdecl2 & hc2 & hlen2 & ch2).
    assert (edecl : (md2, id2, cd2, pd2) = (md1, id1, cd1, pd1)).
    { unshelve eapply declared_projection_to_gen in hdecl1; tea.
      unshelve eapply declared_projection_to_gen in hdecl2; tea.
      destruct (declared_projection_inj hdecl2 hdecl1) as [-> [-> [-> ->]]].
      reflexivity. }
    noconf edecl.
    refine (chain_trans (chain_sym ch1) (chain_trans _ ch2)).
    destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) hc1)
      as (_ & sc1 & hsc1 & _). cbn in hsc1.
    exact (proj_type_join_of hIndInj gaps (ind_params_let_free_of_telescope htel)
             Γ _ _ md1 id1 cd1 pd1 ui1 args1 ui2 args2
             hdecl1 hc1 hc2 hlen1 hlen2
             (hIndC Γ _ _ _ _ _ _ sc1 hdecl1.p1.p1 hsc1 (IHt Γ _ _ hc1 hc2))).
  - (* tFix *)
    destruct (fix_typing_decl hA _ _ eq_refl) as [decl hnth].
    exact (chain_trans (chain_sym (fix_typing_chain hA _ _ _ eq_refl hnth))
                       (fix_typing_chain hB _ _ _ eq_refl hnth)).
  - (* tCoFix *)
    destruct (cofix_typing_decl hA _ _ eq_refl) as [decl hnth].
    exact (chain_trans (chain_sym (cofix_typing_chain hA _ _ _ eq_refl hnth))
                       (cofix_typing_chain hB _ _ _ eq_refl hnth)).
  - (* tPrim *) exfalso. exact (no_typing_tPrim' hA).
Qed.

End Join.

(* Collapse a general chain by reindexing its steps at a common sort.
   [type_join] relates the intermediate sortings, and sort injectivity turns
   those chains into universe comparisons. *)

Section Collapse.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).
Context (hSort : chain_sort_compare Σ) (hProd : chain_tProd_inj Σ)
        (hIndC : ind_chain_collapse_stmt Σ) (hIndInj : ind_type_inj Σ).

Local Definition hJoin : type_join Σ :=
  typing_join gaps htel hSort hProd hIndC hIndInj.

(** Two sorts of one type are related by ONE step, at the sort above the
    second.  This is [cumul_Sort] over the [compare_sort] Property 1 reads
    off the chain [type_join] produces. *)
Lemma sorts_of_type_step {Γ A s s'} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
  Σ ;;; Γ ⊢ tSort s ≤S[Conv] tSort s' : tSort (Sort.super s').
Proof using wfΣ gaps htel hSort hProd hIndC hIndInj.
  intros h h'.
  apply cumul_Sort.
  - exact (typing_wf_local h).
  - exact (typing_wf_sort wfΣ h).
  - exact (typing_wf_sort wfΣ h').
  - exact (hSort Γ s s' (hJoin Γ A (tSort s) (tSort s') h h')).
Qed.

(** Collapsing a chain into ONE conversion.  The chain's steps are at
    different sorts, so each is re-indexed to the next one's before
    [cumul_Trans] composes them, and what supplies the re-indexing is
    [sorts_of_type_step] at the node the two steps share. *)
Lemma chain_collapse {Γ A B s} :
  Σ ;;; Γ |- A : tSort s -> Chain Σ Γ A B ->
  ∑ S, Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort S.
Proof using wfΣ gaps htel hSort hProd hIndC hIndInj.
  intros hA ch. induction ch as [X|X Y Z [S1 st] ch IH] in s, hA |- *.
  - exists s. exact (cumul_Refl typing Σ Γ Conv X (tSort s) hA).
  - destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv X Y (tSort S1) st)
      as [_ hYS1].
    destruct (IH S1 hYS1) as [S2 hYZ].
    destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv Y Z (tSort S2) hYZ)
      as [hYS2 _].
    assert (hS2 : Σ ;;; Γ |- tSort S2 : tSort (Sort.super S2)).
    { apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort wfΣ hYS2)]. }
    pose proof (st2 := cumul_Cumul typing Σ Γ Conv X Y (tSort S1) (tSort S2)
                         (Sort.super S2) st hS2 (sorts_of_type_step hYS1 hYS2)).
    exists S2.
    exact (cumul_Trans typing Σ Γ Conv X Y Z (tSort S2)
             (wf_local_closed_context (typing_wf_local hA)) st2 hYZ).
Qed.

(** [DeepTypeAgree] of Conversion/PCUICNormalComplete.v.  The conversion
    already types both its sides at its own index, so the two given types are
    each joined to that index, and validity sorts the left one. *)
Theorem deep_type_agree_of : DeepTypeAgree Σ.
Proof using wfΣ gaps htel hSort hProd hIndC hIndInj.
  intros Γ t u A B C ht hu hconv.
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv t u C hconv) as [htC huC].
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) ht)
    as (_ & sA & hA & _). cbn in hA.
  exact (chain_collapse hA
           (chain_trans (hJoin Γ t A C ht htC) (hJoin Γ u C B huC hu))).
Qed.

End Collapse.

(** Sort coherence is the remaining premise for composing heterogeneous
    chains directly. It concerns two typings of one type, not normalization
    or algorithmic conversion. It is kept explicit: the following results
    do not establish it from Property 1. *)
Definition SortCoherence {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A s s', typing Σ Γ A (tSort s) -> typing Σ Γ A (tSort s') ->
    compare_sort Σ Conv s s'.

Section CoherentChains.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (boundary : CumulTypingStatement Σ) (hSorts : SortCoherence Σ).

Lemma conversion_reindex_sort {Γ X Y s s'} :
  cumulSpec0 typing Σ Γ Conv X Y (tSort s) ->
  typing Σ Γ X (tSort s') ->
  cumulSpec0 typing Σ Γ Conv X Y (tSort s').
Proof using wfΣ boundary hSorts.
  intros hc hX.
  pose proof (hXs := (boundary _ _ _ _ _ hc).1).
  eapply cumul_Cumul; [exact hc| |].
  - exact (type_Sort Σ Γ s' (typing_wf_local hX) (typing_wf_sort wfΣ hX)).
  - exact (cumul_Sort typing Σ Γ Conv s s' (typing_wf_local hX)
      (typing_wf_sort wfΣ hXs) (typing_wf_sort wfΣ hX)
      (hSorts Γ X s s' hXs hX)).
Qed.

(** Intermediate nodes need not be normal, and each input edge retains its
    own sort. Reindex the edge before recursively composing its suffix. *)
Theorem chain_collapse_at_sort {Γ X Y} (ch : Chain Σ Γ X Y) :
  forall s, typing Σ Γ X (tSort s) ->
    cumulSpec0 typing Σ Γ Conv X Y (tSort s).
Proof using wfΣ boundary hSorts.
  induction ch as [X|X Y Z [S hc] ch IH]; intros s hX.
  - exact (cumul_Refl typing Σ Γ Conv _ _ hX).
  - pose proof (hXY := conversion_reindex_sort hc hX).
    exact (cumul_Trans typing Σ Γ Conv X Y Z (tSort s)
      (typing_closed_context hX) hXY (IH s (boundary _ _ _ _ _ hXY).2)).
Qed.

Context (hInj : TypeCtorInjStatement Σ).

Theorem chain_tProd_inj_of_sort_coherence : chain_tProd_inj Σ.
Proof using wfΣ boundary hSorts hInj.
  intros Γ na0 A0 B0 na A B s0 s hP0 hP ch.
  destruct (inj_tProd hInj hP0 hP (chain_collapse_at_sort ch s0 hP0))
    as [_ [[sA cA] [sB cB]]].
  split.
  - exact (chain_cons (sA; cumul_Sym typing Σ Γ Conv _ _ _ cA) (chain_nil Σ Γ A0)).
  - exact (chain_cons (sB; cB) (chain_nil Σ (Γ ,, vass na0 A0) B)).
Qed.

Theorem typed_product_paths_of_sort_coherence : TypedProductPathInjectivity Σ.
Proof using wfΣ boundary hSorts hInj.
  exact (typed_product_path_injectivity_of_chain boundary chain_tProd_inj_of_sort_coherence).
Qed.

Lemma chain_sort_compare_of_sort_coherence : chain_sort_compare Σ.
Proof using wfΣ boundary hSorts hInj.
  intros Γ s s' ch.
  remember (tSort s) as X eqn:eX. remember (tSort s') as Y eqn:eY.
  destruct ch as [X|X Y Z [S hc] ch]; noconf eX; noconf eY.
  - reflexivity.
  - pose proof (hX := (boundary _ _ _ _ _ hc).1).
    pose proof (cc := chain_collapse_at_sort (chain_cons (S; hc) ch) S hX).
    exact (inj_tSort hInj hX (boundary _ _ _ _ _ cc).2 cc).
Qed.

Lemma ind_chain_collapse_of_sort_coherence : ind_chain_collapse_stmt Σ.
Proof using wfΣ boundary hSorts.
  intros Γ ind mdecl idecl u args Y s hd hX ch.
  exists s. exact (chain_collapse_at_sort ch s hX).
Qed.

Lemma ind_type_inj_of_property_one : ind_type_inj Σ.
Proof using hInj.
  intros Γ i u u' args args' s s' S hX hY hc.
  destruct (inj_tInd hInj hX hY hc) as [_ [hu [md [id [sA [hd sp]]]]]].
  exists md, id, sA. exact (hd, (hu, sp)).
Qed.

Theorem type_agreement_of_sort_coherence (htel : ind_telescope_let_free Σ) :
  DeepTypeAgree Σ.
Proof using wfΣ boundary hSorts hInj.
  intros Γ t u A B C ht hu hc.
  pose proof (join := typing_join boundary htel chain_sort_compare_of_sort_coherence
    chain_tProd_inj_of_sort_coherence ind_chain_collapse_of_sort_coherence
    ind_type_inj_of_property_one).
  destruct (boundary _ _ _ _ _ hc) as [htC huC].
  destruct (validity_sort_full ht) as [s hA].
  exists s. exact (chain_collapse_at_sort
    (chain_trans (join Γ t A C ht htC) (join Γ u C B huC hu)) s hA).
Qed.
End CoherentChains.

(** The obligation above is not claimed to be weaker than type agreement:
    Property 1 recovers it from type agreement on reflexive term conversion.
    This direction makes the remaining logical dependency explicit. *)
Theorem sort_coherence_of_type_agreement {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ} (hInj : TypeCtorInjStatement Σ)
    (hAgree : DeepTypeAgree Σ) : SortCoherence Σ.
Proof.
  intros Γ A s s' h h'.
  destruct (hAgree Γ A A (tSort s) (tSort s') (tSort s) h h'
    (cumul_Refl typing Σ Γ Conv _ _ h)) as [S hc].
  exact (inj_tSort hInj
    (type_Sort Σ Γ s (typing_wf_local h) (typing_wf_sort wfΣ h))
    (type_Sort Σ Γ s' (typing_wf_local h') (typing_wf_sort wfΣ h')) hc).
Qed.
