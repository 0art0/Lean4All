(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICClosedTyp PCUICGlobalEnv
  PCUICValidity PCUICValidityFull PCUICCumulTyping PCUICIndSpine PCUICContextConversionTyp
  PCUICAlgoConvSound PCUICNormal PCUICNormalSound.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Decoding applies only to the literal instance syntax, not to arbitrary
    deep terms. It will be used to read back unapplied global heads. *)
Fixpoint read_normal_instance (n : normal_form) : option Instance.t :=
  match n with
  | nfNil => Some []
  | nfCons (nfUniverse u) ns => option_map (cons u) (read_normal_instance ns)
  | _ => None
  end.

Lemma read_normal_instance_encode u : read_normal_instance (normal_instance u) = Some u.
Proof. induction u; cbn; [reflexivity|now rewrite IHu]. Qed.

Create Rewrite HintDb head_readback.
#[local] Hint Rewrite read_normal_instance_encode : head_readback.

Lemma read_normal_instance_decode n u :
  read_normal_instance n = Some u -> n = normal_instance u.
Proof.
  induction n in u |- *; cbn; try discriminate.
  - intros e. inversion e. reflexivity.
  - destruct n1; cbn; try discriminate.
    destruct (read_normal_instance n2) as [us|] eqn:e; cbn; try discriminate.
    intros h. inversion h; subst. cbn. f_equal. now apply IHn2.
Qed.

Lemma normal_instance_eqb_spec phi u v :
  normal_form_eqb phi (normal_instance u) (normal_instance v) = true <->
  cmp_universe_instance (eq_universe phi) u v.
Proof.
  induction u as [|u us IH] in v |- *; destruct v as [|v vs]; cbn;
    try (split; intro h; [discriminate|inversion h]).
  - split; [intro; constructor|intro; reflexivity].
  - rewrite andb_true_iff normal_universe_eqb_spec IH.
    split; [intros [h hs]; now constructor|intro h; inversion h; auto].
Qed.

(** Sorts, variables, opaque constants, and inductive heads without arguments.
    In particular [nfInd] is accepted only at an empty argument normal form. *)
Definition normal_head_atom (n : normal_form) : option term :=
  match n with
  | nfConst c ns => option_map (tConst c) (read_normal_instance ns)
  | nfInd i ns nfNil => option_map (tInd i) (read_normal_instance ns)
  | _ => normal_atom n
  end.

Inductive normal_head_view : normal_form -> term -> Type :=
| head_view_rel i : normal_head_view (nfRel i) (tRel i)
| head_view_sort s : normal_head_view (nfSort s) (tSort s)
| head_view_const c u : normal_head_view (nfConst c (normal_instance u)) (tConst c u)
| head_view_ind i u : normal_head_view (nfInd i (normal_instance u) nfNil) (tInd i u).

Lemma normal_head_atom_view n a : normal_head_atom n = Some a -> normal_head_view n a.
Proof.
  destruct n; cbn [normal_head_atom normal_atom]; try discriminate.
  - intros e. inversion e; subst. constructor.
  - intros e. inversion e; subst. constructor.
  - destruct (read_normal_instance n) as [us|] eqn:e; cbn; try discriminate.
    intros h. inversion h; subst. apply read_normal_instance_decode in e. subst n. constructor.
  - destruct n2; cbn; try discriminate.
    destruct (read_normal_instance n1) as [us|] eqn:e; cbn; try discriminate.
    intros h. inversion h; subst. apply read_normal_instance_decode in e. subst n1. constructor.
Qed.

Definition normal_head_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A A' s =>
      typing Σ Γ A (tSort s) * cumulSpec0 typing Σ Γ Conv A A' (tSort s)
  | nj_red_term Γ t t' A _ =>
      typing Σ Γ t A * cumulSpec0 typing Σ Γ Conv t t' A
  | nj_type Γ A n s | nj_type_whnf Γ A n s =>
      forall a, normal_head_atom n = Some a ->
        typing Σ Γ a (tSort s) * cumulSpec0 typing Σ Γ Conv A a (tSort s)
  | nj_normal Γ t n A _ _ | nj_normal_whnf Γ t n A _ _
  | nj_neutral Γ t n A _ =>
      forall a, normal_head_atom n = Some a ->
        typing Σ Γ a A * cumulSpec0 typing Σ Γ Conv t a A
  | nj_spine _ _ args ns _ => ns = nfNil -> args = []
  | _ => unit
  end.

(** The head atom of a neutral normal form is the neutral itself. This is
    what lets the neutral soundness clauses ignore the inferred type. *)
Definition neutral_head_atom_prop (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ t n _ _ => forall a, normal_head_atom n = Some a -> a = t
  | _ => unit
  end.

Lemma normal_derivation_neutral_head_atom {cf : checker_flags} Σ j
  (h : normal_derivation Σ j) : neutral_head_atom_prop j.
Proof.
  induction h; cbn [neutral_head_atom_prop normal_head_atom normal_atom] in *;
    try exact tt; try (intros ? ?; discriminate).
  - intros a0 ea. now inversion ea.
  - autorewrite with head_readback. intros a0 ea. now inversion ea.
  - exact IHh1.
Qed.

Section HeadSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma normal_derivation_head_sound j (h : normal_derivation Σ j) : normal_head_sound Σ j.
Proof.
  induction h; cbn [normal_head_sound normal_head_atom normal_atom] in *;
    autorewrite with head_readback in *; cbn in *; try exact tt;
    try (intros atom eAtom; discriminate eAtom);
    try (intro eSpine; discriminate eSpine).
  all: try (split; assumption).
  all: try (intros atom eAtom; inversion eAtom; subst; split; [assumption|now apply cumul_Refl]).
  all: try assumption.
  all: try reflexivity.
  - intros atom eAtom. destruct (IHh2 atom eAtom) as [ha hc]. split; [exact ha|].
    eapply cumul_Trans; [exact (typing_closed_context IHh1.1)|exact IHh1.2|exact hc].
  - destruct ns; cbn; try (intros atom eAtom; discriminate eAtom).
    specialize (IHh eq_refl). subst args. cbn in *.
    intros atom eAtom. inversion eAtom; subst. split; [assumption|now apply cumul_Refl].
  - intros atom eAtom. destruct (IHh2 atom eAtom) as [ha hc].
    pose proof (PCUICWfUniverses.typing_wf_sort wfΣ t) as ws.
    pose proof (PCUICWfUniverses.typing_wf_sort wfΣ ha) as ws'.
    split.
    + exact (typing_retype_sort_eqb ws e ha).
    + exact (conv_retype_sort_eqb (typing_wf_local t) ws ws' e hc).
  - intros atom eAtom. destruct (IHh3 atom eAtom) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|exact IHh1.1|now apply spec_sym_pb].
    + eapply cumul_Cumul; [|exact IHh1.1|now apply spec_sym_pb].
      eapply cumul_Trans; [exact (typing_closed_context IHh2.1)|exact IHh2.2|exact hc].
  - destruct ns; cbn; try (intros atom eAtom; discriminate eAtom).
    specialize (IHh2 eq_refl). subst args. cbn in *.
    intros atom eAtom. inversion eAtom; subst. split; [assumption|now apply cumul_Refl].
  - intros atom eAtom.
    pose proof (normal_derivation_neutral_head_atom Σ _ h2 atom eAtom) as ->.
    split; [assumption|now apply cumul_Refl].
  - intros atom eAtom. inversion eAtom; subst.
    assert (ht : Σ;;; Γ |- tRel i : lift0 (S i) (decl_type decl))
      by (apply type_Rel; [exact (typing_wf_local t)|assumption]).
    split; [exact ht|now apply cumul_Refl].
  - intros atom eAtom. destruct (IHh1 atom eAtom) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|eassumption|exact IHh2.2].
    + eapply cumul_Cumul; [exact hc|eassumption|exact IHh2.2].
Qed.

Lemma deep_type_head_atom_sound Γ A n s a :
  deep_type Σ Γ A n s -> normal_head_atom n = Some a ->
  typing Σ Γ a (tSort s) * cumulSpec0 typing Σ Γ Conv A a (tSort s).
Proof. intros h. exact (normal_derivation_head_sound _ h a). Qed.

Lemma deep_normal_head_atom_sound Γ t n A nA s a :
  deep_normal Σ Γ t n A nA s -> normal_head_atom n = Some a ->
  typing Σ Γ a A * cumulSpec0 typing Σ Γ Conv t a A.
Proof. intros h. exact (normal_derivation_head_sound _ h a). Qed.

Lemma typed_constant_instance Γ c u T decl :
  declared_constant Σ c decl -> typing Σ Γ (tConst c u) T ->
  consistent_instance_ext Σ decl.(cst_universes) u.
Proof.
  intros hd ht. destruct (inversion_Const_consistent ht) as [decl' [hd' hu]].
  pose proof (declared_constant_to_gen (wfΣ := wfΣ) hd) as hd0.
  pose proof (declared_constant_to_gen (wfΣ := wfΣ) hd') as hd1.
  pose proof (declared_constant_inj _ _ hd0 hd1) as e. now subst decl'.
Qed.

Lemma typed_inductive_instance Γ i u T mdecl idecl :
  declared_inductive Σ i mdecl idecl -> typing Σ Γ (tInd i u) T ->
  consistent_instance_ext Σ mdecl.(ind_universes) u.
Proof.
  intros hd ht.
  exact (fst (ind_app_type_args hd (typing_ind_app_type ht i u [] eq_refl))).
Qed.

End HeadSoundness.

Section InstanceCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** These congruences hold at the type actually assigned to the source,
    including an arbitrary [type_Cumul] chain. The target typing supplies
    universe declaredness; equality of universe expressions alone does not. *)
Lemma cumulSpec_const_instance_at_type Γ t T (ht : typing Σ Γ t T) :
  forall c u v T', t = tConst c u -> typing Σ Γ (tConst c v) T' ->
    cmp_universe_instance (compare_universe Σ Conv) u v ->
    cumulSpec0 typing Σ Γ Conv t (tConst c v) T.
Proof.
  induction ht; intros headName u0 v T' eHead hv he; try discriminate eHead.
  - inversion eHead; subst.
    eapply cumul_Const; try eassumption. now eapply typed_constant_instance.
  - eapply cumul_Cumul; [exact (IHht1 wfΣ _ _ _ _ eHead hv he)|exact ht2|exact c].
Qed.

Lemma cumulSpec_ind_instance_at_type Γ t T (ht : typing Σ Γ t T) :
  forall i u v T', t = tInd i u -> typing Σ Γ (tInd i v) T' ->
    cmp_universe_instance (compare_universe Σ Conv) u v ->
    cumulSpec0 typing Σ Γ Conv t (tInd i v) T.
Proof.
  induction ht; intros headName u0 v T' eHead hv he; try discriminate eHead.
  - inversion eHead; subst.
    eapply cumul_Ind; try eassumption. now eapply typed_inductive_instance.
  - eapply cumul_Cumul; [exact (IHht1 wfΣ _ _ _ _ eHead hv he)|exact ht2|exact c].
Qed.

End InstanceCongruence.

Section Comparison.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma normal_head_atoms_eqb_sound Γ nA nB a b T :
  typing Σ Γ a T -> typing Σ Γ b T ->
  normal_head_atom nA = Some a -> normal_head_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv a b T.
Proof.
  intros ha hb ea eb he.
  destruct (normal_head_atom_view _ _ ea), (normal_head_atom_view _ _ eb);
    cbn [normal_form_eqb] in he; try discriminate.
  - apply Nat.eqb_eq in he. subst. now apply cumul_Refl.
  - apply normal_sort_eqb_spec in he.
    eapply cumulSpec_sort_eq_at_type; [exact ha|reflexivity| |exact he].
    exact (inversion_Sort_wf hb).
  - apply andb_true_iff in he as [ec eu]. apply eqb_eq in ec. subst.
    eapply cumulSpec_const_instance_at_type; [exact ha|reflexivity|exact hb|].
    now apply normal_instance_eqb_spec in eu.
  - rewrite andb_true_r in he.
    apply andb_true_iff in he as [ei eu]. apply eqb_eq in ei. subst.
    eapply cumulSpec_ind_instance_at_type; [exact ha|reflexivity|exact hb|].
    now apply normal_instance_eqb_spec in eu.
Qed.

(** A genuine heterogeneous comparison: the two normalizations may live in
    convertible contexts. Only their declarative readbacks are transported;
    no stability theorem for raw normalization is assumed. *)
Lemma deep_type_head_comparison_context Γ Δ A B nA nB s a b :
  conv_ctx Σ Γ Δ ->
  deep_type Σ Γ A nA s -> deep_type Σ Δ B nB s ->
  normal_head_atom nA = Some a -> normal_head_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hctx hA hB ea eb he.
  destruct (deep_type_head_atom_sound _ _ _ _ _ hA ea) as [ha ca].
  destruct (deep_type_head_atom_sound _ _ _ _ _ hB eb) as [hb cb].
  pose proof (typing_wf_local ha) as wfΓ.
  pose proof (context_conversion_typing hctx wfΓ hb) as hb'.
  pose proof (context_conversion_cumulSpec0 hctx wfΓ cb) as cb'.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)| |now apply cumul_Sym].
  exact (normal_head_atoms_eqb_sound _ _ _ _ _ _ ha hb' ea eb he).
Qed.

Lemma deep_type_head_comparison_sound Γ A B nA nB s a b :
  deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
  normal_head_atom nA = Some a -> normal_head_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB ea eb he.
  destruct (deep_type_head_atom_sound _ _ _ _ _ hA ea) as [ha ca].
  destruct (deep_type_head_atom_sound _ _ _ _ _ hB eb) as [hb cb].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)| |now apply cumul_Sym].
  exact (normal_head_atoms_eqb_sound _ _ _ _ _ _ ha hb ea eb he).
Qed.

Lemma deep_normal_head_comparison_sound Γ t u n m A nA mA s s' a b :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A mA s' ->
  normal_head_atom n = Some a -> normal_head_atom m = Some b ->
  normal_form_eqb Σ n m = true ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu ea eb he.
  destruct (deep_normal_head_atom_sound _ _ _ _ _ _ _ ht ea) as [ha ca].
  destruct (deep_normal_head_atom_sound _ _ _ _ _ _ _ hu eb) as [hb cb].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)| |now apply cumul_Sym].
  exact (normal_head_atoms_eqb_sound _ _ _ _ _ _ ha hb ea eb he).
Qed.

(** The term version also allows different expected types. Their conversion
    is a separate premise, precisely the smaller type-comparison goal of a
    heterogeneous soundness proof. *)
Lemma deep_normal_head_comparison_context Γ Δ t u n m A B nA nB s s' a b :
  conv_ctx Σ Γ Δ -> cumulSpec0 typing Σ Γ Conv B A (tSort s) ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B nB s' ->
  normal_head_atom n = Some a -> normal_head_atom m = Some b ->
  normal_form_eqb Σ n m = true ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros hctx cBA ht hu ea eb he.
  destruct (deep_normal_head_atom_sound _ _ _ _ _ _ _ ht ea) as [ha ca].
  destruct (deep_normal_head_atom_sound _ _ _ _ _ _ _ hu eb) as [hb cb].
  pose proof (typing_wf_local ha) as wfΓ.
  pose proof (deep_type_typing _ _ _ _ _ (deep_normal_boundary _ _ _ _ _ _ _ ht)) as tA.
  assert (hb' : typing Σ Γ b A).
  { eapply type_Cumul; [exact (context_conversion_typing hctx wfΓ hb)|exact tA|].
    now apply spec_conv_pb. }
  assert (cb' : cumulSpec0 typing Σ Γ Conv u b A).
  { eapply cumul_Cumul; [exact (context_conversion_cumulSpec0 hctx wfΓ cb)|exact tA|].
    now apply spec_conv_pb. }
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)| |now apply cumul_Sym].
  exact (normal_head_atoms_eqb_sound _ _ _ _ _ _ ha hb' ea eb he).
Qed.

Lemma deep_normal_proof_comparison_context Γ Δ t u A B nA nB p q s s' :
  conv_ctx Σ Γ Δ -> cumulSpec0 typing Σ Γ Conv B A (tSort s) ->
  deep_normal Σ Γ t (nfProof p) A nA s ->
  deep_normal Σ Δ u (nfProof q) B nB s' ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros hctx cBA ht hu.
  destruct (normal_derivation_proof_sound _ _ ht _ eq_refl) as [tT hi].
  destruct (normal_derivation_proof_sound _ _ hu _ eq_refl) as [tU _].
  eapply cumul_PI; [exact tT| |exact hi].
  eapply type_Cumul.
  - exact (context_conversion_typing hctx (typing_wf_local tT) tU).
  - exact (deep_type_typing _ _ _ _ _ (deep_normal_boundary _ _ _ _ _ _ _ ht)).
  - now apply spec_conv_pb.
Qed.

(** The product clause with head-atomic components. The domain sort and its
    binder relevance agree explicitly, as required by [cumul_Prod]. The
    codomains are normalized in their OWN contexts, then compared in the left
    one using the proved domain conversion. The conclusion is at the product
    sort of these component derivations, not an arbitrary reassigned sort. *)
Lemma deep_product_head_components_sound Γ na na' A A' B B'
    nA nA' nB nB' s1 s2 a a' b b' :
  isSortRel s1 na.(binder_relevance) ->
  deep_type Σ Γ A nA s1 -> deep_type Σ Γ A' nA' s1 ->
  deep_type Σ (Γ ,, vass na A) B nB s2 ->
  deep_type Σ (Γ ,, vass na' A') B' nB' s2 ->
  normal_head_atom nA = Some a -> normal_head_atom nA' = Some a' ->
  normal_head_atom nB = Some b -> normal_head_atom nB' = Some b' ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) nA nB)
    (nfProd na'.(binder_relevance) nA' nB') = true ->
  cumulSpec0 typing Σ Γ Conv (tProd na A B) (tProd na' A' B')
    (tSort (Sort.sort_of_product s1 s2)).
Proof.
  intros hr hA hA' hB hB' ea ea' eb eb' he.
  cbn [normal_form_eqb] in he.
  apply andb_true_iff in he as [he eB].
  apply andb_true_iff in he as [er eA]. apply eqb_eq in er.
  pose proof (deep_type_head_comparison_sound _ _ _ _ _ _ _ _ hA hA' ea ea' eA) as cA.
  pose proof (deep_type_typing _ _ _ _ _ hA) as tA.
  pose proof (deep_type_typing _ _ _ _ _ hA') as tA'.
  assert (hctx : conv_ctx Σ (Γ ,, vass na A) (Γ ,, vass na' A')).
  { constructor; [exact (cumul_ctx_pb_refl (typing_wf_local tA))|].
    exact (all_decls_alpha_vass er (cA, tA')). }
  eapply cumul_Prod; [exact er| |exact cA|].
  - exact (tt, existT _ s1 (tA, conj eq_refl hr)).
  - exact (deep_type_head_comparison_context _ _ _ _ _ _ _ _ _
      hctx hB hB' eb eb' eB).
Qed.

(** Eta soundness for head-atomic domain, codomain and body outputs. Unlike
    the earlier eta regression, the functions may have different convertible
    products as their assigned types. Both the binder context and the body's
    expected type are transported before using the declarative eta rule.
    This is a clause of the future mutual proof, not general eta soundness
    for arbitrary deep normal forms. *)
Lemma deep_eta_head_components_sound Γ na na' f g A A' B B'
    nA nA' nB nB' nf ng s1 s2 a a' b b' v w :
  isSortRel s1 na.(binder_relevance) ->
  typing Σ Γ f (tProd na A B) -> typing Σ Γ g (tProd na' A' B') ->
  deep_type Σ Γ A nA s1 -> deep_type Σ Γ A' nA' s1 ->
  deep_type Σ (Γ ,, vass na A) B nB s2 ->
  deep_type Σ (Γ ,, vass na' A') B' nB' s2 ->
  deep_normal Σ (Γ ,, vass na A) (tApp (lift0 1 f) (tRel 0)) nf B nB s2 ->
  deep_normal Σ (Γ ,, vass na' A') (tApp (lift0 1 g) (tRel 0)) ng B' nB' s2 ->
  normal_head_atom nA = Some a -> normal_head_atom nA' = Some a' ->
  normal_head_atom nB = Some b -> normal_head_atom nB' = Some b' ->
  normal_head_atom nf = Some v -> normal_head_atom ng = Some w ->
  normal_form_eqb Σ (nfLambda na.(binder_relevance) nA nB nf)
    (nfLambda na'.(binder_relevance) nA' nB' ng) = true ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na A B).
Proof.
  intros hr tf tg hA hA' hB hB' hf hg ea ea' eb eb' ev ew he.
  cbn [normal_form_eqb] in he.
  apply andb_true_iff in he as [ePi eBody].
  pose proof ePi as ePi'.
  apply andb_true_iff in ePi' as [erA eB].
  apply andb_true_iff in erA as [er eA]. apply eqb_eq in er.
  pose proof (deep_type_head_comparison_sound _ _ _ _ _ _ _ _ hA hA' ea ea' eA) as cA.
  pose proof (deep_type_typing _ _ _ _ _ hA) as tA.
  pose proof (deep_type_typing _ _ _ _ _ hA') as tA'.
  assert (hj : lift_typing typing Σ Γ (j_vass_s na A s1)).
  { exact (tt, existT _ s1 (tA, conj eq_refl hr)). }
  assert (hctx : conv_ctx Σ (Γ ,, vass na A) (Γ ,, vass na' A')).
  { constructor; [exact (cumul_ctx_pb_refl (typing_wf_local tA))|].
    exact (all_decls_alpha_vass er (cA, tA')). }
  pose proof (deep_type_head_comparison_context _ _ _ _ _ _ _ _ _
    hctx hB hB' eb eb' eB) as cB.
  pose proof (deep_product_head_components_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hr hA hA' hB hB' ea ea' eb eb' ePi) as cPi.
  eapply cumul_η_fun.
  - exact (tt, existT _ s1 (tA, conj I hr)).
  - exact tf.
  - eapply type_Cumul; [exact tg| |now apply spec_sym_pb].
    exact (type_Prod Σ Γ na A B s1 s2 hj (deep_type_typing _ _ _ _ _ hB)).
  - eapply deep_normal_head_comparison_context;
      [exact hctx|now apply cumul_Sym|exact hf|exact hg|exact ev|exact ew|exact eBody].
Qed.
End Comparison.
