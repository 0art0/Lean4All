(* Distributed under the terms of the MIT license. *)
(** Two products whose stored sorts are COMPARED, not shared.

    [cumul_Prod] compares the two products' stored sorts, so two convertible
    well typed products may carry syntactically distinct ones.  While
    [dtca_Prod] forced the two sorts to be the same term, no constructor of
    [deep_type_ctor_agree] related such a pair, since [dtca_ne] wants both sides
    neutral and a product is not, so [Property1] was refutable: the theorem at
    the end of this file was [Property1 Σ -> False].  Now that [dtca_Prod]
    compares the sorts, the same example is an agreement, and this file is the
    regression test for it. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity.
Import TypingCertificates.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ComparedProductSorts.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The two sorts the two products store.  They are comparable and distinct,
    which is what [cumul_Prod] allows and [dtca_Prod] cannot say. *)
Context (s1 s2 : sort).
Context (hw1 : wf_sort Σ s1) (hw2 : wf_sort Σ s2).
Context (hcmp : compare_sort Σ Conv s1 s2) (hne : s1 <> s2).
Context (hrel1 : isSortRel s1 Relevant) (hrel2 : isSortRel s2 Relevant).
(* The codomain's sort, assumed well formed exactly as the regression examples
   of [PCUICNormalDerivationTests] assume it. *)
Context (hSProp : wf_sort Σ sSProp).
Context (hwsuper : wf_sort Σ (Sort.super sSProp)).

Definition obs_na : aname :=
  {| binder_name := nAnon; binder_relevance := Relevant |}.

(** A context whose only entry has type [tSort s1], so that [tRel 0] is a term
    of that type and can serve as a domain at [s1] and, after one [type_Cumul],
    at [s2]. *)
Definition obs_Γ : context := [vass obs_na (Sort.super s1) (tSort s1)].
Definition obs_dom := tRel 0.
Definition obs_cod := tSort sSProp.
Definition obs_scod := Sort.super sSProp.
Definition obs_P1 := tProd obs_na s1 obs_scod obs_dom obs_cod.
Definition obs_P2 := tProd obs_na s2 obs_scod obs_dom obs_cod.

Lemma obs_sort_super : isSortRel (Sort.super s1) Relevant.
Proof using All. destruct s1; reflexivity. Qed.

Lemma obs_context_wf : wf_local Σ obs_Γ.
Proof using All.
  constructor; [constructor|].
  split; [exact tt|].
  exists (Sort.super s1). split; [|split].
  - apply type_Sort; [constructor|exact hw1].
  - reflexivity.
  - exact obs_sort_super.
Qed.

Lemma obs_dom_s1 : typing Σ obs_Γ obs_dom (tSort s1).
Proof using All.
  exact (type_Rel Σ obs_Γ 0 (vass obs_na (Sort.super s1) (tSort s1))
           obs_context_wf eq_refl).
Qed.

Lemma obs_sorts_conv :
  cumulSpec0 typing Σ obs_Γ Conv (tSort s1) (tSort s2) (tSort (Sort.super s2)).
Proof using All.
  apply cumul_Sort; [exact obs_context_wf|exact hw1|exact hw2|exact hcmp].
Qed.

Lemma obs_dom_s2 : typing Σ obs_Γ obs_dom (tSort s2).
Proof using All.
  eapply type_Cumul; [exact obs_dom_s1| |exact obs_sorts_conv].
  apply type_Sort; [exact obs_context_wf|exact hw2].
Qed.

Lemma obs_judge_s1 :
  lift_typing typing Σ obs_Γ (j_vass_s obs_na obs_dom s1).
Proof using All.
  split; [exact tt|].
  exists s1. split; [exact obs_dom_s1|split; [reflexivity|exact hrel1]].
Qed.

Lemma obs_judge_s2 :
  lift_typing typing Σ obs_Γ (j_vass_s obs_na obs_dom s2).
Proof using All.
  split; [exact tt|].
  exists s2. split; [exact obs_dom_s2|split; [reflexivity|exact hrel2]].
Qed.

Lemma obs_cod_typing s (hj : lift_typing typing Σ obs_Γ (j_vass_s obs_na obs_dom s)) :
  typing Σ (obs_Γ ,, vass obs_na s obs_dom) obs_cod (tSort obs_scod).
Proof using All.
  apply type_Sort; [|exact hSProp].
  constructor; [exact obs_context_wf|exact hj].
Qed.

Lemma obs_P1_typing :
  typing Σ obs_Γ obs_P1 (tSort (Sort.sort_of_product s1 obs_scod)).
Proof using All.
  eapply type_Prod; [exact obs_judge_s1|exact (obs_cod_typing s1 obs_judge_s1)].
Qed.

Lemma obs_P2_typing :
  typing Σ obs_Γ obs_P2 (tSort (Sort.sort_of_product s2 obs_scod)).
Proof using All.
  eapply type_Prod; [exact obs_judge_s2|exact (obs_cod_typing s2 obs_judge_s2)].
Qed.

(** The two products are convertible: [cumul_Prod] compares their stored
    sorts rather than sharing them. *)
Lemma obs_products_conv :
  cumulSpec0 typing Σ obs_Γ Conv obs_P1 obs_P2
    (tSort (Sort.sort_of_product s1 obs_scod)).
Proof using All.
  eapply cumul_Prod.
  - reflexivity.
  - exact hcmp.
  - exact hw2.
  - reflexivity.
  - exact hwsuper.
  - exact obs_judge_s1.
  - apply cumul_Refl. exact obs_dom_s1.
  - apply cumul_Refl. exact (obs_cod_typing s1 obs_judge_s1).
Qed.

Lemma obs_whnf_P1 : whnf Σ obs_Γ obs_P1.
Proof using All. apply dn_whnf_prod. Qed.

Lemma obs_whnf_P2 : whnf Σ obs_Γ obs_P2.
Proof using All. apply dn_whnf_prod. Qed.

(** The agreement the two products stand in.  This is what [Property1] has to
    produce for them, and it is now expressible: the two stored sorts are
    related by [compare_sort], not by being the same term. *)
Theorem obs_products_agree :
  deep_type_ctor_agree Σ obs_Γ Conv obs_P1 obs_P2.
Proof using All.
  unfold obs_P1, obs_P2. eapply dtca_Prod.
  - reflexivity.
  - exact hcmp.
  - exact hw2.
  - reflexivity.
  - exact hwsuper.
  - split; [exact obs_dom_s1|split; [exact obs_dom_s1|]].
    apply cumul_Refl. exact obs_dom_s1.
  - split; [exact (obs_cod_typing s1 obs_judge_s1)|
      split; [exact (obs_cod_typing s1 obs_judge_s1)|]].
    apply cumul_Refl. exact (obs_cod_typing s1 obs_judge_s1).
Qed.

(** And the two products really are a pair [Property1] is asked about: both are
    weak head normal, both are typed at a sort, and they are convertible. *)
Theorem obs_property1_instance (hInj : Property1 Σ) :
  deep_type_ctor_agree Σ obs_Γ Conv obs_P1 obs_P2.
Proof using All.
  exact (hInj obs_Γ Conv obs_P1 obs_P2
    (Sort.sort_of_product s1 obs_scod) (Sort.sort_of_product s2 obs_scod)
    (Sort.sort_of_product s1 obs_scod)
    obs_whnf_P1 obs_whnf_P2 obs_P1_typing obs_P2_typing obs_products_conv).
Qed.

End ComparedProductSorts.
