(* Distributed under the terms of the MIT license. *)
(** * Uniqueness of types

    [Conversion/PCUICNormalComplete.DeepTypeAgree], the statement that two
    convertible terms have convertible types, which that file calls the
    standard principality theorem and assumes for deep comparison
    completeness.

    It splits in two.  A conversion already types both its sides at its own
    index, by [PCUICCumulTyping.cumulSpec0_typing], so all that is left is the
    ONE-TERM statement: any two types of one term are related.  That is
    [type_join] below, stated over [Chain], the reflexive transitive closure
    of one [cumulSpec0] step at a sort index, because a typing derivation
    produces its type through a SEQUENCE of [type_Cumul] steps and each of
    them is at a sort of its own. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
     PCUICLiftSubst
     PCUICUnivSubst PCUICEquality PCUICCumulativitySpec PCUICTyping
     PCUICGlobalEnv PCUICCumulTyping
     PCUICAlgoConv PCUICAlgoConvSubst PCUICNormalLegacy PCUICOpenStatements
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
    assert (edcl : Some decl0 = Some decl) by (rewrite -hnth; eassumption).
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
    assert (edcl : Some decl0 = Some decl) by (rewrite -hnth; eassumption).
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

(** The two eliminations whose conclusion type is built from the SCRUTINEE's
    type, so that two derivations may read different argument spines off it.

    Each takes the two scrutinee types related by ONE conversion at a sort,
    which is the form Property 1 consumes; section 3 below produces it from the
    chain the induction hands over.  So no chain reasoning is left in either:
    what is open is Property 1's [conv_spine] output carried under the
    predicate's telescope, respectively under the projection's substitution. *)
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

(* ========================================================================== *)
(** * 3. Collapsing a chain between two applied inductives                    *)
(*                                                                            *)
(*  The two statements of section 2 take a CHAIN, because that is what the    *)
(*  induction hands them, and Property 1 consumes a single conversion.  In     *)
(*  general a chain does not collapse: its steps are at different sorts, and   *)
(*  re-indexing them is uniqueness of types again.  At an applied INDUCTIVE    *)
(*  it does, and without circularity: every node of such a chain weak head     *)
(*  reduces to an applied inductive of the same declaration, and the sorts an  *)
(*  applied inductive inhabits are all chain-related to the one its            *)
(*  declaration announces, which is section 15 of PCUICInjectivity.v with the  *)
(*  chain kept rather than projected.                                          *)
(* ========================================================================== *)

Section IndChainCollapse.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** A weak head reduction of a TYPE is a chain: (O2) turns each step into a
    conversion at the sort, and the sort survives the step. *)
Lemma whred_chain {Γ X Y s} :
  Σ ;;; Γ |- X : tSort s -> whred (Σ := Σ) Γ X Y -> Chain Σ Γ X Y.
Proof using wfΣ hO2 gaps.
  intros hX r. revert s hX. induction r as [X|X X' Y st r ih]; intros s hX.
  - apply chain_nil.
  - pose proof (hc := hO2 Γ X X' (tSort s) hX st).
    pose proof (hX' := snd (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hc)).
    eapply chain_cons; [exists s; exact hc|exact (ih s hX')].
Qed.

(** Subject reduction along a weak head reduction, (O2) read the other way. *)
Lemma whred_subject {Γ t t' T} :
  Σ ;;; Γ |- t : T -> whred (Σ := Σ) Γ t t' -> Σ ;;; Γ |- t' : T.
Proof using wfΣ hO2 gaps.
  intros ht r. revert T ht. induction r as [t|t v u st r ih]; intros T ht;
    [exact ht|].
  exact (ih T (snd (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _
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
              (Σ := Σ) (telescope_chain_app_of_inj hTest hInj hO2 hWhnf gaps)
              Γ ind u args (tSort s) mdecl idecl decli hiat) as (T' & sp & ch).
  pose proof (harity := ind_type_arity (Σ := Σ) (u := u) decli).
  pose proof sp as sp'. rewrite harity in sp'.
  destruct (arity_spine_sort (Σ := Σ) _ sp') as [Δ' eT']. subst T'.
  destruct (ind_app_type_args (Σ := Σ) decli hiat) as [cu _].
  pose proof (hX := type_arity_spine (Σ := Σ)
                      (type_Ind Σ Γ ind u mdecl idecl (typing_wf_local hs)
                         decli cu) sp).
  destruct (Nat.eq_dec (context_assumptions Δ') 0) as [h0|hne].
  2:{ exfalso.
      destruct (whred_telescope_assumption (Σ := Σ) (Γ := Γ) #|Δ'| Δ'
                  ((ind_sort idecl)@[u]) (le_n _) hne) as (nb & Ab & Bb & r).
      pose proof (e := chain_shape hTest hInj hO2 hWhnf gaps ch _ _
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
  - destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv X Z (tSort S1) st) as [_ hZ1].
    destruct (conv_agree_of hInj hO2 hWhnf gaps st)
      as (X' & Z' & rX' & wX' & rZ & wZ & ag).
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest) rX' wX'
                       rX (whnf_tInd Σ Γ ind u args)).
    subst X'.
    destruct (agree_ind_right ag) as (u' & args' & ->).
    destruct (IH S1 u' args' hZ1 rZ) as [S2 hZY].
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv Z Y (tSort S2) hZY)
      as [hZ2 _].
    pose proof (hZ'1 := whred_subject hZ1 rZ).
    pose proof (hZ'2 := whred_subject hZ2 rZ).
    pose proof (cs := sort_chain_leq_of_inj hTest hInj hO2 hWhnf gaps Γ S1 S2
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
  (gaps : cumul_typing_gaps Σ) : letin_type_congr Σ.
Proof.
  intros Γ na b B A A' hj ch.
  pose proof (hjs := lift_sorting_extract hj).
  pose proof (hB := unlift_TypUniv hjs).
  pose proof (hb := hjs.1).
  induction ch as [X|X Y Z [sA st] ch IH].
  1: apply chain_nil.
  eapply chain_cons; [|exact IH]. exists sA.
  destruct (cumulSpec0_typing Σ wfΣ gaps _ Conv _ _ _ st) as [hX _].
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
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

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
  pose proof (ag := hInj Γ Conv _ _ s1 s2 S (whnf_tInd Σ Γ _ _ _)
                      (whnf_tInd Σ Γ _ _ _) hs1 hs2 hconv).
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  1:{ exfalso. destruct H as (s0 & s0' & e1 & _).
      exact (tSort_not_mkApps_tInd (eq_sym e1)). }
  1:{ exfalso. destruct H as (na0 & na0' & a0 & a0' & b0 & b0' & e1 & _).
      exact (tProd_not_mkApps_tInd (eq_sym e1)). }
  2:{ exfalso. destruct H as [hne _]. exact (whne_tInd_False hne). }
  destruct H as (i0 & u0 & u0' & args0 & args0' & e1 & e2 & hcmp
                 & md0 & id0 & sA & decli0 & sp).
  destruct (mkApps_nApp_inj (tInd (proj_ind pr) ui) (tInd i0 u0) args args0
              eq_refl e1) as [ei ea].
  noconf ei. subst args0.
  destruct (mkApps_nApp_inj (tInd (proj_ind pr) ui') (tInd (proj_ind pr) u0')
              args' args0' eq_refl e2) as [ei' ea'].
  noconf ei'. subst args0'.
  assert (edecl : (md0, id0) = (mdecl, idecl)).
  { unshelve eapply declared_inductive_to_gen in decli0; tea.
    unshelve eapply declared_inductive_to_gen in decli; tea.
    destruct (declared_inductive_inj decli0 decli) as [-> ->]. reflexivity. }
  noconf edecl.
  pose proof (harity := ind_type_arity (Σ := Σ) (u := ui) decli).
  rewrite harity in sp.
  (* a record has no indices, so the arity is the parameter telescope *)
  destruct (on_declared_projection declp) as [[_ hctors] [[[_ onps] _] _]].
  pose proof (hidx := on_projs_noidx _ _ _ _ _ _ onps).
  destruct (ind_indices idecl) as [|di dl] eqn:eidx; [|discriminate hidx].
  rewrite /app_context /= in sp harity.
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
  { rewrite context_assumptions_subst_instance hnp. exact hlen1. }
  (* the spine becomes a substitution for the parameters, at both instances *)
  pose proof (hcs := conv_spine_conv_subslet gaps ((ind_params mdecl)@[ui])
                       wfΓ wfPu hassPu hlenP sp).
  pose proof (hrel := conv_ctx_rel_subst_instance gaps (ind_params mdecl)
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
  { rewrite List.length_rev. len. rewrite -(assumption_context_len hassp). len. }
  assert (hlenr' : #|List.rev args'| = #|(ind_params mdecl)@[ui']|).
  { rewrite List.length_rev. len. rewrite -(assumption_context_len hassp). len. }
  (* the scrutinee completes it for the whole projection context *)
  assert (hfull : conv_subslet2 (Σ := Σ) Γ (c :: List.rev args)
                    (c :: List.rev args')
                    ((projection_context_gen pr.(proj_ind) mdecl idecl)@[ui])
                    ((projection_context_gen pr.(proj_ind) mdecl idecl)@[ui'])).
  { rewrite (subst_instance_projection_context_gen cu)
            (subst_instance_projection_context_gen cu').
    rewrite /projection_context esm esm'.
    apply conv_subslet2_ass; [exact hcs2| | |].
    - rewrite subst_mkApps /= (map_subst_to_extended_list _ _ hassPu hlenr)
              List.rev_involutive. exact hc1.
    - rewrite subst_mkApps /= (map_subst_to_extended_list _ _ hassPu' hlenr')
              List.rev_involutive. exact hc2.
    - rewrite subst_mkApps /= (map_subst_to_extended_list _ _ hassPu hlenr)
              List.rev_involutive.
      exact (cumul_Refl typing Σ Γ Conv c _ hc1). }
  pose proof (hfin := decl_term_conv_subst gaps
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
Context (hInj : TypeCtorInjStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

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
  pose proof (ag := hInj Γ Conv _ _ s1 s2 S (whnf_tInd Σ Γ _ _ _)
                      (whnf_tInd Σ Γ _ _ _) hs1 hs2 hconv).
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  1:{ exfalso. destruct H as (s0 & s0' & e1 & _).
      exact (tSort_not_mkApps_tInd (eq_sym e1)). }
  1:{ exfalso. destruct H as (na0 & na0' & a0 & a0' & b0 & b0' & e1 & _).
      exact (tProd_not_mkApps_tInd (eq_sym e1)). }
  2:{ exfalso. destruct H as [hne _]. exact (whne_tInd_False hne). }
  destruct H as (i0 & u0 & u0' & args0 & args0' & e1 & e2 & hcmp
                 & md0 & id0 & sA & decli0 & sp).
  destruct (mkApps_nApp_inj (tInd ci.(ci_ind) p.(puinst)) (tInd i0 u0) _ args0
              eq_refl e1) as [ei ea].
  noconf ei. subst args0.
  destruct (mkApps_nApp_inj (tInd ci.(ci_ind) p.(puinst))
              (tInd ci.(ci_ind) u0') _ args0' eq_refl e2) as [ei' ea'].
  noconf ei'. subst args0'.
  assert (edecl : (md0, id0) = (mdecl, idecl)).
  { unshelve eapply declared_inductive_to_gen in decli0; tea.
    unshelve eapply declared_inductive_to_gen in decli; tea.
    destruct (declared_inductive_inj decli0 decli) as [-> ->]. reflexivity. }
  noconf edecl.
  rewrite (ind_type_arity (Σ := Σ) decli) in sp.
  clear ag e1 e2 hcmp decli0.
  (* the spine, as a substitution for the whole arity *)
  pose proof hside as hside0.
  destruct hside0 as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel
                      indinst notcofin].
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rewrite (onNpars (on_declared_inductive decli).1). symmetry.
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
  { rewrite (ctx_inst_length indinst) context_assumptions_rev. reflexivity. }
  pose proof (hcsall := conv_spine_conv_subslet gaps _ wfΓ wfall hassall
                          hlenall sp).
  pose proof (hl := PCUICSubslet.subslet_length (conv_subslet_left hcsall)).
  pose proof (hl' := PCUICSubslet.subslet_length (conv_subslet_right hcsall)).
  rewrite (assumption_context_len hassp) in hnp.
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
  rewrite eexp in hidxalpha.
  assert (hassP : assumption_context
                    (inst_case_context p.(pparams) p.(puinst) (ind_indices idecl)))
    by exact (assumption_context_subst_ctx _ _ _
                (assumption_context_subst_instance _ _ hassi)).
  assert (hassidx : assumption_context Δidx)
    by exact (assumption_context_alpha (eq_context_upto_names_sym hidxalpha)
                hassP).
  pose proof (hlenidx := PCUICContextSubst.context_subst_assumptions_length hcsidx).
  pose proof (esind := context_subst_assumption_rev hassidx hcsidx).
  rewrite esind in hty.
  pose proof (spfull := arity_spine_it_mkProd_or_LetIn_sort
                          (typing_wf_sort wfΣ hret) spP).
  rewrite epred in spfull.
  destruct (arity_spine_split Δidx (tProd na ty (tSort ps)) indices [c]
              (tSort ps) hassidx ltac:(lia) spfull) as (sp1 & sp2).
  cbn in sp1, sp2. rewrite hty in sp1, sp2.
  pose proof (hconv := conv_subslet_alpha hidx
                         (eq_context_upto_names_sym hidxalpha)).
  assert (hlen1 : #|indices| = context_assumptions Δidx) by lia.
  assert (hlenI1 : #|indices| = #|indices'|) by lia.
  assert (sp1' : arity_spine (Σ := Σ) Γ
                   (it_mkProd_or_LetIn Δidx (tProd na ty (tSort ps)))
                   (indices ++ [])
                   (tProd na (mkApps (tInd ci p.(puinst))
                                (p.(pparams) ++ indices)) (tSort ps)))
    by (rewrite app_nil_r; exact sp1).
  pose proof (hcas1 := conv_arity_spine_of_conv_subslet (aa := []) Δidx
                         hassidx hlen1 hlenI1 hconv sp1').
  rewrite !app_nil_r in hcas1.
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
  { rewrite -epred. exact hptm. }
  pose proof (hfin := cumul_mkApps_conv_arity_spine hcas ptm ptm
                        (cumul_Refl typing Σ Γ Conv ptm _ hptm')).
  eapply chain_cons; [exists ps; exact hfin|apply chain_nil].
Qed.

End CaseJoin.

(* ========================================================================== *)
(** * 7. The induction                                                        *)
(*                                                                            *)
(*  On the TERM.  Each shape determines the rule that concluded at it, so the *)
(*  two derivations differ only in the premises they chose, and section 1     *)
(*  reads those off.  Seven shapes leave no choice at all; the binder shapes  *)
(*  lift the induction hypothesis through a congruence; [tApp] cuts the two   *)
(*  products with [chain_tProd_inj] and substitutes; and the two eliminations *)
(*  are sections 5 and 6.                                                     *)
(* ========================================================================== *)

Section Join.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).
Context (htel : ind_telescope_let_free Σ).

(** A chain between two sorts is a [compare_sort], by Property 1. *)
Local Lemma chain_sorts_compare {Γ a b} :
  Chain Σ Γ (tSort a) (tSort b) -> compare_sort Σ Conv a b.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intro ch.
  exact (sort_chain_leq_of_inj hTest hInj hO2 hWhnf gaps Γ a b
           (chain_sort_chain ch)).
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
Proof using wfΣ hTest hInj hO2 hWhnf gaps htel.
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
    destruct (chain_tProd_inj_of_inj hTest hInj hO2 hWhnf gaps Γ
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
    exact (case_type_join_of hInj gaps htel Γ _ _ _ md1 id1 indices1 indices2 ps1 hdecl1 hside1 hret1 hc1 hc2
             (ind_chain_collapse hTest hInj hO2 hWhnf gaps hdecl1
                (IHt Γ _ _ hc1 hc2) sc1 _ _ hsc1 (whred_refl Γ _))).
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
    exact (proj_type_join_of hInj gaps (ind_params_let_free_of_telescope htel)
             Γ _ _ md1 id1 cd1 pd1 ui1 args1 ui2 args2
             hdecl1 hc1 hc2 hlen1 hlen2
             (ind_chain_collapse hTest hInj hO2 hWhnf gaps hdecl1.p1.p1
                (IHt Γ _ _ hc1 hc2) sc1 _ _ hsc1 (whred_refl Γ _))).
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

(* ========================================================================== *)
(** * 8. Collapsing a chain, and [DeepTypeAgree]                              *)
(*                                                                            *)
(*  A chain is not a conversion: its steps are at different sort indices and  *)
(*  [cumul_Trans] composes only at a fixed one.  What re-indexes them is      *)
(*  [type_join], section 7's theorem, read at an intermediate node of the     *)
(*  chain, together with Property 1: two sorts of one type are chain-related, *)
(*  and a chain between sorts is a [compare_sort].                            *)
(* ========================================================================== *)

Section Collapse.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).
Context (htel : ind_telescope_let_free Σ).

Local Definition hJoin : type_join Σ :=
  typing_join hTest hInj hO2 hWhnf gaps htel.

(** Two sorts of one type are related by ONE step, at the sort above the
    second.  This is [cumul_Sort] over the [compare_sort] Property 1 reads
    off the chain [type_join] produces. *)
Lemma sorts_of_type_step {Γ A s s'} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
  Σ ;;; Γ ⊢ tSort s ≤S[Conv] tSort s' : tSort (Sort.super s').
Proof using wfΣ hTest hInj hO2 hWhnf gaps htel.
  intros h h'.
  apply cumul_Sort.
  - exact (typing_wf_local h).
  - exact (typing_wf_sort wfΣ h).
  - exact (typing_wf_sort wfΣ h').
  - exact (sort_chain_leq_of_inj hTest hInj hO2 hWhnf gaps Γ s s'
             (chain_sort_chain (hJoin Γ A (tSort s) (tSort s') h h'))).
Qed.

(** Collapsing a chain into ONE conversion.  The chain's steps are at
    different sorts, so each is re-indexed to the next one's before
    [cumul_Trans] composes them, and what supplies the re-indexing is
    [sorts_of_type_step] at the node the two steps share. *)
Lemma chain_collapse {Γ A B s} :
  Σ ;;; Γ |- A : tSort s -> Chain Σ Γ A B ->
  ∑ S, Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort S.
Proof using wfΣ hTest hInj hO2 hWhnf gaps htel.
  intros hA ch. induction ch as [X|X Y Z [S1 st] ch IH] in s, hA |- *.
  - exists s. exact (cumul_Refl typing Σ Γ Conv X (tSort s) hA).
  - destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv X Y (tSort S1) st)
      as [_ hYS1].
    destruct (IH S1 hYS1) as [S2 hYZ].
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv Y Z (tSort S2) hYZ)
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
Theorem deep_type_agree_closed : DeepTypeAgree Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps htel.
  intros Γ t u A B C ht hu hconv.
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u C hconv) as [htC huC].
  destruct (validity_mod (validity_global_of (wfΣ := wfΣ)) ht)
    as (_ & sA & hA & _). cbn in hA.
  exact (chain_collapse hA
           (chain_trans (hJoin Γ t A C ht htC) (hJoin Γ u C B huC hu))).
Qed.

End Collapse.

(* ========================================================================== *)
(** * 9. Uniqueness of types, closed                                          *)
(*                                                                            *)
(*  [DeepTypeAgree] costs only the global residues this development carries   *)
(*  everywhere, Property 1, and the standing let-free restriction on declared *)
(*  arities, and so do the two relevance statements it carries.               *)
(* ========================================================================== *)

Section Closed.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).
Context (htel : ind_telescope_let_free Σ).

(** [relevance_exclusive] of Conversion/PCUICNormalLegacy.v. *)
Theorem relevance_exclusive_closed : relevance_exclusive Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps htel.
  exact (relevance_exclusive_of_agree hTest hInj hO2 hWhnf gaps
           (deep_type_agree_closed hTest hInj hO2 hWhnf gaps htel)).
Qed.

(** [RelSortUniqueStatement], the [hRelUniq] of Conversion/PCUICAlgoConvType.v. *)
Theorem rel_sort_unique_closed : RelSortUniqueStatement Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps htel.
  exact (rel_sort_unique_of_agree hTest hInj hO2 hWhnf gaps
           (deep_type_agree_closed hTest hInj hO2 hWhnf gaps htel)).
Qed.

End Closed.
