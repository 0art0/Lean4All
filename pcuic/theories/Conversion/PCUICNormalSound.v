(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICClosedTyp
  PCUICValidity PCUICValidityFull PCUICWfUniverses PCUICAlgoConvSound
  PCUICUnivInstanceCongr PCUICNormal.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** The atomic fragment already has a literal readback. Proof markers and
    compound normal forms require the heterogeneous, dependent comparison
    argument; they are deliberately not treated as atomic here. *)
Definition normal_atom (n : normal_form) : option term :=
  match n with
  | nfSort s => Some (tSort s)
  | nfRel i => Some (tRel i)
  | _ => None
  end.

Definition normal_atom_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A A' s =>
      typing Σ Γ A (tSort s) * cumulSpec0 typing Σ Γ Conv A A' (tSort s)
  | nj_red_term Γ t t' A _ =>
      typing Σ Γ t A * cumulSpec0 typing Σ Γ Conv t t' A
  | nj_type Γ A n s | nj_type_whnf Γ A n s =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a (tSort s) * cumulSpec0 typing Σ Γ Conv A a (tSort s)
  | nj_normal Γ t n A _ _ | nj_normal_whnf Γ t n A _ _
  | nj_neutral Γ t n A _ =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a A * cumulSpec0 typing Σ Γ Conv t a A
  | _ => unit
  end.

Section Soundness.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A mutual proof about the actual normalization relation. In particular,
    type reductions may contain irrelevant matches: their existing typed
    reduction decorations suffice here. No deep-comparison soundness or
    completeness property is assumed by this proof. *)
Lemma normal_derivation_atom_sound j (h : normal_derivation Σ j) : normal_atom_sound Σ j.
Proof.
  induction h; cbn [normal_atom_sound normal_atom] in *; try exact tt;
    try (intros atom eAtom; discriminate eAtom).
  - split; assumption.
  - split; assumption.
  - intros a e.
    destruct (IHh2 a e) as [ha hc]. split; [exact ha|].
    eapply cumul_Trans; [exact (typing_closed_context IHh1.1)|exact IHh1.2|exact hc].
  - intros a e. inversion e; subst. split; [assumption|now apply cumul_Refl].
  - assumption.
  - intros atom eAtom. destruct (IHh3 atom eAtom) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|exact IHh1.1|].
      now apply spec_sym_pb.
    + eapply cumul_Cumul; [|exact IHh1.1|now apply spec_sym_pb].
      eapply cumul_Trans; [exact (typing_closed_context IHh2.1)|exact IHh2.2|exact hc].
  - intros a e. inversion e; subst. split; [assumption|now apply cumul_Refl].
  - assumption.
  - intros a e. inversion e; subst. split; [assumption|now apply cumul_Refl].
  - intros a e. destruct (IHh a e) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|eassumption|now apply spec_conv_pb].
    + eapply cumul_Cumul; [exact hc|eassumption|now apply spec_conv_pb].
Qed.

Lemma deep_type_atom_sound Γ A n s a :
  deep_type Σ Γ A n s -> normal_atom n = Some a ->
  typing Σ Γ a (tSort s) * cumulSpec0 typing Σ Γ Conv A a (tSort s).
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

Lemma deep_normal_atom_sound Γ t n A nA s a :
  deep_normal Σ Γ t n A nA s -> normal_atom n = Some a ->
  typing Σ Γ a A * cumulSpec0 typing Σ Γ Conv t a A.
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

(** Equal sorts can be compared at any type already assigned to the left
    sort, including a type reached by an arbitrary chain of [type_Cumul]. *)
Lemma cumulSpec_sort_eq_at_type Γ t T (ht : typing Σ Γ t T) :
  forall s s', t = tSort s -> wf_sort Σ s' -> eq_sort Σ s s' ->
    cumulSpec0 typing Σ Γ Conv t (tSort s') T.
Proof.
  induction ht; intros sAtom sAtom' eAtom wAtom eqAtom; try discriminate eAtom.
  - inversion eAtom; subst sAtom.
    eapply cumul_Cumul with (A := tSort (Sort.super sAtom'))
      (s := Sort.super (Sort.super s)).
    + now apply cumul_Sort.
    + apply type_Sort; [assumption|now apply wf_sort_super].
    + apply cumul_Sort; [assumption|now apply wf_sort_super|now apply wf_sort_super|].
      apply (cmp_sort_super (pb := Conv)). now symmetry.
  - eapply cumul_Cumul; [exact (IHht1 wfΣ _ _ eAtom wAtom eqAtom)|exact ht2|exact c].
Qed.

Lemma normal_atoms_eqb_sound Γ nA nB a b T :
  typing Σ Γ a T -> typing Σ Γ b T ->
  normal_atom nA = Some a -> normal_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv a b T.
Proof.
  intros ha hb ea eb he.
  destruct nA, nB; cbn [normal_atom] in ea, eb; try discriminate;
    inversion ea; inversion eb; subst; cbn [normal_form_eqb] in he;
    try discriminate.
  - apply Nat.eqb_eq in he. subst. now apply cumul_Refl.
  - apply normal_sort_eqb_spec in he.
    eapply cumulSpec_sort_eq_at_type; [exact ha|reflexivity| |exact he].
    exact (inversion_Sort_wf hb).
Qed.

(** The actual boolean comparator is sound for sort and variable outputs,
    even when their source types are not in weak-head normal form. Universe
    expressions need only be equal modulo the environment's constraints. *)
Lemma deep_type_atomic_comparison_sound Γ A B nA nB s a b :
  deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
  normal_atom nA = Some a -> normal_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB ea eb he.
  destruct (deep_type_atom_sound _ _ _ _ _ hA ea) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eb) as [hb cb].
  pose proof (normal_atoms_eqb_sound Γ nA nB a b (tSort s) ha hb ea eb he) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  now apply cumul_Sym.
Qed.

(** At an atomic term output, the two derivations can choose different
    sorting universes and expected type normal forms. The comparison holds
    at their common assigned type. This includes the [dn_normal_red] case,
    which must transport conversion back from the reduced expected type. *)
Lemma deep_normal_atomic_comparison_sound Γ t u n m A nA mA s s' a b :
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m A mA s' ->
  normal_atom n = Some a -> normal_atom m = Some b ->
  normal_form_eqb Σ n m = true ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu ea eb he.
  destruct (deep_normal_atom_sound _ _ _ _ _ _ _ ht ea) as [ha ca].
  destruct (deep_normal_atom_sound _ _ _ _ _ _ _ hu eb) as [hb cb].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)| |now apply cumul_Sym].
  exact (normal_atoms_eqb_sound Γ n m a b A ha hb ea eb he).
Qed.
End Soundness.

(** Source sorting is a structural property of type normalization. *)
Definition normalization_type_sorting {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A _ s | nj_type Γ A _ s | nj_type_whnf Γ A _ s =>
      typing Σ Γ A (tSort s)
  | _ => unit
  end.

Lemma normal_derivation_type_sorting {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_type_sorting Σ j.
Proof. induction h; cbn [normalization_type_sorting] in *; try exact tt; assumption. Qed.

Lemma deep_type_typing {cf : checker_flags} Σ Γ A n s :
  deep_type Σ Γ A n s -> typing Σ Γ A (tSort s).
Proof. exact (normal_derivation_type_sorting Σ (nj_type Γ A n s)). Qed.

(** A type normalization supplies a typed, declaratively justified weak-head
    reduct already. Extracting this certificate uses its [dn_red_type]
    decoration, not a theorem about the soundness of arbitrary raw steps.
    This is the normalization interface needed to avoid the legacy loop
    from chain injectivity back to head-reduction soundness. *)
Definition type_whnf_certificate {cf : checker_flags} Σ Γ A s : Type :=
  ∑ B, PCUICNormal.whred Σ Γ A B * PCUICNormal.whnf Σ Γ B *
    typing Σ Γ B (tSort s) * cumulSpec0 typing Σ Γ Conv A B (tSort s).

Definition normalization_type_head {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A B s =>
      PCUICNormal.whred Σ Γ A B * PCUICNormal.whnf Σ Γ B *
      cumulSpec0 typing Σ Γ Conv A B (tSort s)
  | nj_type Γ A _ s => type_whnf_certificate Σ Γ A s
  | _ => unit
  end.

Lemma normal_derivation_type_head {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_type_head Σ j.
Proof.
  induction h; cbn [normalization_type_head] in *; try exact tt.
  - exact ((h1, h2), c).
  - destruct IHh1 as [[hr hw] hc]. exists A'. split; [split|exact hc].
    + exact (hr, hw).
    + exact (normal_derivation_type_sorting Σ _ h2).
Qed.

Lemma deep_type_whnf_certificate {cf : checker_flags} Σ Γ A n s :
  deep_type Σ Γ A n s -> type_whnf_certificate Σ Γ A s.
Proof. exact (normal_derivation_type_head Σ (nj_type Γ A n s)). Qed.

Definition normalize_type_with_certificate {cf : checker_flags} {Σ : global_env_ext}
    {norm : DeepNormalizationIn Σ} Γ A s (hA : typing Σ Γ A (tSort s)) :
    type_whnf_certificate Σ Γ A s.
Proof.
  destruct (deep_type_normalization_in Γ A s hA) as [n hn].
  exact (deep_type_whnf_certificate Σ Γ A n s hn).
Defined.

Lemma type_whnf_certificate_comparison {cf : checker_flags} (Σ : global_env_ext)
    {wfΣ : wf Σ} Γ pb A B s
    (hA : type_whnf_certificate Σ Γ A s) (hB : type_whnf_certificate Σ Γ B s) :
  cumulSpec0 typing Σ Γ pb A B (tSort s) ->
  cumulSpec0 typing Σ Γ pb hA.π1 hB.π1 (tSort s).
Proof.
  destruct hA as [A' [[[rA wA] tA] cA]], hB as [B' [[[rB wB] tB] cB]].
  cbn. intro hc.
  eapply cumul_Trans; [exact (typing_closed_context tA)| |].
  - now apply cumul_Sym.
  - eapply cumul_Trans; [exact (typing_closed_context tA)|exact hc|].
    apply cumul_Sym. now apply cumul_Sym.
Qed.

(** Source typing of the term judgments, simultaneously with the type
    reduction decoration needed to move [dn_normal_red] back to its original
    expected type. Neutral typing is inferred at its displayed type; its
    displayed sorting level is not asserted here. *)
Definition normalization_source_typing {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A A' s =>
      typing Σ Γ A (tSort s) * cumulSpec0 typing Σ Γ Conv A A' (tSort s)
  | nj_red_term Γ t _ A _ | nj_normal Γ t _ A _ _
  | nj_normal_whnf Γ t _ A _ _ | nj_neutral Γ t _ A _ => typing Σ Γ t A
  | _ => unit
  end.

Section TypingBoundary.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma normal_derivation_source_typing j (h : normal_derivation Σ j) :
  normalization_source_typing Σ j.
Proof.
  induction h; cbn [normalization_source_typing] in *; try exact tt; try assumption.
  - split; assumption.
  - eapply type_Cumul; [exact IHh2|exact IHh1.1|]. now apply spec_sym_pb.
  - destruct (validity_sort_full IHh2) as [s hPi].
    eapply type_App; [exact hPi|exact IHh2|exact IHh5].
  - eapply type_Proj; [exact d|exact IHh4|eassumption|].
    exact (deep_type_typing _ _ _ _ _ h3).
  - exact (ic_case_typing d).
  - eapply type_Cumul; [exact IHh|eassumption|now apply spec_conv_pb].
Qed.

Lemma deep_normal_typing Γ t n A nA s :
  deep_normal Σ Γ t n A nA s ->
  typing Σ Γ A (tSort s) * typing Σ Γ t A.
Proof.
  intro h. split.
  - exact (deep_type_typing _ _ _ _ _ (deep_normal_boundary _ _ _ _ _ _ _ h)).
  - exact (normal_derivation_source_typing _ h).
Qed.

Lemma deep_normal_whnf_typing Γ t n A nA s :
  deep_normal_whnf Σ Γ t n A nA s ->
  typing Σ Γ A (tSort s) * typing Σ Γ t A.
Proof.
  intro h. split.
  - exact (normal_derivation_type_sorting _ _ (deep_normal_whnf_boundary _ _ _ _ _ _ _ h)).
  - exact (normal_derivation_source_typing _ h).
Qed.

Lemma deep_neutral_typing Γ t n A s :
  normal_derivation Σ (nj_neutral Γ t n A s) -> typing Σ Γ t A.
Proof. exact (normal_derivation_source_typing (nj_neutral Γ t n A s)). Qed.

(** Lift a comparison of the reduced types back to their sources. This is
    the outer [dn_type_red] step of a deep comparison soundness proof. *)
Lemma deep_red_type_comparison_sound Γ A A' B B' s :
  normal_derivation Σ (nj_red_type Γ A A' s) ->
  normal_derivation Σ (nj_red_type Γ B B' s) ->
  cumulSpec0 typing Σ Γ Conv A' B' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB hc.
  destruct (normal_derivation_atom_sound _ hA) as [tA cA].
  destruct (normal_derivation_atom_sound _ hB) as [tB cB].
  eapply cumul_Trans; [exact (typing_closed_context tA)|exact cA|].
  eapply cumul_Trans; [exact (typing_closed_context tA)|exact hc|now apply cumul_Sym].
Qed.
End TypingBoundary.

Definition normalization_proof_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ t n A _ _ => forall p, n = nfProof p ->
      typing Σ Γ t A * is_irrelevant typing Σ Γ A
  | nj_normal_whnf _ _ n _ _ _ | nj_neutral _ _ n _ _ =>
      forall p, n = nfProof p -> False
  | _ => unit
  end.

(** Only proof erasure can produce [nfProof]; neutral normalization cannot.
    Its source is typed at the same proposition that appears in the output
    boundary. No general deep-comparison theorem is used. *)
Lemma normal_derivation_proof_sound {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_proof_sound Σ j.
Proof.
  induction h; cbn [normalization_proof_sound] in *; try exact tt;
    try (intros proofNF eProof; discriminate eProof); try assumption.
  - intros proofNF eProof. split; [assumption|].
    exists sProp. split; [exact (deep_type_typing _ _ _ _ _ h)|reflexivity].
  - intros proofNF eProof. exfalso. exact (IHh3 proofNF eProof).
Qed.

Lemma deep_normal_proof_comparison_sound {cf : checker_flags} Σ Γ t u A nA mA p q s s' :
  deep_normal Σ Γ t (nfProof p) A nA s ->
  deep_normal Σ Γ u (nfProof q) A mA s' ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu.
  destruct (normal_derivation_proof_sound _ _ ht _ eq_refl) as [ht' hi].
  destruct (normal_derivation_proof_sound _ _ hu _ eq_refl) as [hu' _].
  now apply cumul_PI.
Qed.
