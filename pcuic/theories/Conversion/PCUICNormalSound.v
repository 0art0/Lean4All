(* Distributed under the terms of the MIT license. *)
(** Established cases and transport lemmas for deep comparison soundness. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp
  PCUICEndpointTyping PCUICContextConversionTyp PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICProofSubstitution
  PCUICInstTyp PCUICInstDef PCUICLiftSubst PCUICSigmaCalculus
  PCUICWeakeningTyp PCUICCtxInst PCUICAnnotatedProjection
  PCUICProjectionConversion PCUICRenameDef PCUICRenameTyp
  PCUICAnnotatedBeta PCUICSubstCongr
  PCUICContextSubst PCUICSubslet PCUICCaseInstantiation.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalFormEquality PCUICNormalInjectivity.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The full comparison theorem to be established: both terms are normalized
    at the same assigned type, and the finite comparison of their forms is
    enough for declarative conversion. *)
Definition DeepNormalComparisonSound {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ t u A n m nA mA s s',
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Γ u m A mA s' ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv t u A.

(** A comparison under a binder moves the right normalization derivation
    into the left context. *)
(** Identity substitutions only inspect declaration types and bodies.  The
    stored sort is checked by [wf_local] in the target context. *)
Definition normal_ctx_data_eq (Γ Δ : context) : Type :=
  All2 (fun d d' => decl_type d = decl_type d' ×
    decl_body d = decl_body d') Γ Δ.

Lemma normal_ctx_data_eq_refl {Γ} : normal_ctx_data_eq Γ Γ.
Proof.
  induction Γ as [|d Γ ih]; constructor; [split; reflexivity|exact ih].
Qed.

Lemma normal_ctx_data_eq_snoc {Γ Δ d d'} :
  normal_ctx_data_eq Γ Δ ->
  decl_type d = decl_type d' -> decl_body d = decl_body d' ->
  normal_ctx_data_eq (Γ ,, d) (Δ ,, d').
Proof. intros h ht hb. constructor; [exact (ht, hb)|exact h]. Qed.

Lemma normal_ctx_data_eq_vass_sort {Γ na na' s s' A} :
  normal_ctx_data_eq
    (Γ ,, vass na s A) (Γ ,, vass na' s' A).
Proof.
  apply normal_ctx_data_eq_snoc; [exact normal_ctx_data_eq_refl|reflexivity|reflexivity].
Qed.

Lemma normal_ctx_data_eq_identity {cf : checker_flags}
    {Σ : global_env_ext} {Γ Δ} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ -> Σ ;;; Δ ⊢ ids : Γ.
Proof.
  intros he hw. split.
  - intros x decl hn. rw subst_ids.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' [ht _]]].
    rw ht. exact (type_Rel Σ Δ x decl' hw hn').
  - intros x decl hn b hb.
    destruct (All2_nth_error_Some _ _ he hn) as [decl' [hn' [ht hbody]]].
    rw hbody in hb.
    left. exists x, decl'.
    split; [reflexivity|]. split; [exact hn'|]. cbn. split.
    + rw hb. f_equal. sigma. reflexivity.
    + rw ht. sigma. reflexivity.
Qed.

Lemma normal_ctx_data_eq_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ t T} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ ->
  typing Σ Γ t T -> typing Σ Δ t T.
Proof.
  intros he hw ht.
  pose proof (type_inst hw (normal_ctx_data_eq_identity he hw) ht) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_ctx_data_eq_cumul {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ pb t u T} :
  normal_ctx_data_eq Γ Δ -> wf_local Σ Δ ->
  cumulSpec0 typing Σ Γ pb t u T ->
  cumulSpec0 typing Σ Δ pb t u T.
Proof.
  intros he hw hc.
  pose proof (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ hc).1) as hwΓ.
  pose proof (cumulSpec0_inst hw (normal_ctx_data_eq_identity he hw)
    (wf_local_closed_context hwΓ) hc) as h.
  now rw !subst_ids in h.
Qed.

Lemma normal_vass_sort_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na na' s s' A t T} :
  wf_local Σ (Γ ,, vass na' s' A) ->
  typing Σ (Γ ,, vass na s A) t T ->
  typing Σ (Γ ,, vass na' s' A) t T.
Proof.
  intros hw ht.
  exact (normal_ctx_data_eq_typing wfΣ normal_ctx_data_eq_vass_sort hw ht).
Qed.

Lemma normal_vass_sort_cumul {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ na na' s s' A pb t u T} :
  wf_local Σ (Γ ,, vass na' s' A) ->
  cumulSpec0 typing Σ (Γ ,, vass na s A) pb t u T ->
  cumulSpec0 typing Σ (Γ ,, vass na' s' A) pb t u T.
Proof.
  intros hw hc.
  exact (normal_ctx_data_eq_cumul wfΣ normal_ctx_data_eq_vass_sort hw hc).
Qed.

(** The move is context conversion, which is what transports a typing or a
    conversion from the right context to the left one. *)
Definition normal_ctx_move {cf : checker_flags} (Σ : global_env_ext)
    (Δ Γ : context) : Type :=
  conv_ctx Σ Δ Γ × wf_local Σ Δ.

Lemma normal_ctx_move_refl {cf : checker_flags} {Σ : global_env_ext} {Γ} :
  wf_local Σ Γ -> normal_ctx_move Σ Γ Γ.
Proof. intro h. exact (cumul_ctx_pb_refl h, h). Qed.

Lemma normal_ctx_move_typing {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ t A} :
  normal_ctx_move Σ Δ Γ -> typing Σ Γ t A -> typing Σ Δ t A.
Proof.
  intros [hc hw] ht.
  exact (context_conversion_typing hc hw ht).
Qed.

Lemma normal_ctx_move_cumul {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ pb t u A} :
  normal_ctx_move Σ Δ Γ ->
  cumulSpec0 typing Σ Γ pb t u A ->
  cumulSpec0 typing Σ Δ pb t u A.
Proof.
  intros [hc hw] h.
  exact (context_conversion_cumulSpec0 hc hw h).
Qed.

(** A move is a CONVERSION of contexts, so it gives a comparison in both
    directions once both contexts are known to be well formed.  The two are
    what a substitution congruence asks for: one to carry a judgement to the
    left context, the other to compare the two substitutions there. *)
Lemma normal_ctx_move_both {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ} :
  normal_ctx_move Σ Δ Γ -> wf_local Σ Γ ->
  (cumul_ctx Σ Δ Γ × cumul_ctx Σ Γ Δ)%type.
Proof.
  intros [hc hw] hwΓ.
  exact (conv_ctx_cumul_ctx hc,
    conv_ctx_cumul_ctx (conv_ctx_sym hw hwΓ hc)).
Qed.

Lemma normal_ctx_move_vass {cf : checker_flags} {Σ : global_env_ext}
    {Δ Γ na na' s A A'} :
  normal_ctx_move Σ Δ Γ ->
  wf_local Σ (Δ ,, vass na' s A') ->
  eq_binder_annot na' na ->
  cumulSpec0 typing Σ Δ Conv A' A (tSort s) ->
  typing Σ Δ A (tSort s) ->
  normal_ctx_move Σ (Δ ,, vass na' s A') (Γ ,, vass na s A).
Proof.
  intros [hc hw] hw' e hAA' hA. split.
  - constructor; [exact hc|].
    eapply all_decls_alpha_vass; [exact e|].
    split; [exact hAA'|exact hA].
  - exact hw'.
Qed.

(** The same step for a let declaration.  Its body is only required to be
    convertible, not identical, which is what a comparison of two contexts
    computed from different parameters provides. *)
Lemma normal_ctx_move_vdef {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Γ na na' s b b' A A'} :
  normal_ctx_move Σ Δ Γ ->
  wf_local Σ (Δ ,, vdef na' s b' A') ->
  eq_binder_annot na' na ->
  cumulSpec0 typing Σ Δ Conv b' b A' ->
  cumulSpec0 typing Σ Δ Conv A' A (tSort s) ->
  typing Σ Δ A (tSort s) ->
  normal_ctx_move Σ (Δ ,, vdef na' s b' A') (Γ ,, vdef na s b A).
Proof.
  intros [hc hw] hw' e hbb' hAA' hA. split.
  - constructor; [exact hc|].
    eapply all_decls_alpha_vdef; [exact e| |].
    + split; [exact hbb'|exact (cumul_typing wfΣ _ _ _ _ _ hbb').2].
    + split; [exact hAA'|exact hA].
  - exact hw'.
Qed.

(** [Ξ] has the declaration types of the right context and the stored sorts
    of the left one.  It lets context conversion handle changed domains while
    identity substitution handles changed sort annotations. *)
Definition normal_ctx_bridge {cf : checker_flags} (Σ : global_env_ext)
    (Γ Δ : context) : Type :=
  ∑ Ξ, normal_ctx_move Σ Γ Ξ ×
    normal_ctx_data_eq Δ Ξ × wf_local Σ Ξ.

Lemma normal_ctx_bridge_refl {cf : checker_flags} {Σ : global_env_ext} {Γ} :
  wf_local Σ Γ -> normal_ctx_bridge Σ Γ Γ.
Proof.
  intro hw. exists Γ.
  exact (normal_ctx_move_refl hw, (normal_ctx_data_eq_refl, hw)).
Qed.

Lemma normal_ctx_bridge_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ t T} :
  normal_ctx_bridge Σ Γ Δ -> typing Σ Δ t T -> typing Σ Γ t T.
Proof.
  intros [Ξ [hm [he hw]]] ht.
  apply (normal_ctx_move_typing wfΣ hm).
  exact (normal_ctx_data_eq_typing wfΣ he hw ht).
Qed.

Lemma normal_ctx_bridge_cumul {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ pb t u T} :
  normal_ctx_bridge Σ Γ Δ ->
  cumulSpec0 typing Σ Δ pb t u T ->
  cumulSpec0 typing Σ Γ pb t u T.
Proof.
  intros [Ξ [hm [he hw]]] hc.
  apply (normal_ctx_move_cumul wfΣ hm).
  exact (normal_ctx_data_eq_cumul wfΣ he hw hc).
Qed.

Definition DeepTypeContextComparisonAt {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ A B m S S',
    normal_ctx_bridge Σ Γ Δ ->
    deep_type Σ Γ A n S -> deep_type Σ Δ B m S' ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv A B (tSort S).

Definition DeepNormalContextComparisonAt {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s ->
    deep_normal Σ Δ u m B mA s' ->
    normal_form_eqb Σ n m = true ->
    typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.

Definition DeepNeutralContextComparisonAt {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  forall Γ Δ t u A B s s' m,
    normal_ctx_bridge Σ Γ Δ ->
    normal_derivation Σ (nj_neutral Γ t n A s) ->
    normal_derivation Σ (nj_neutral Δ u m B s') ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv t u A.

Definition neutral_nf (n : normal_form) : bool :=
  match n with
  | nfRel _ | nfConst _ _ | nfApp _ _ _ _ _ _ _
  | nfCase _ _ _ _ _ _ _ _ _ _ _
  | nfProj _ _ _ _ _ | nfFix _ _ _ => true
  | _ => false
  end.

Definition neutral_nf_property (j : normalization_judgment) : Type :=
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => unit end.

Lemma normal_derivation_neutral_nf {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : neutral_nf_property j.
Proof. induction h; cbn [neutral_nf_property neutral_nf] in *; auto. Qed.

Lemma neutral_nf_eqb phi n m :
  neutral_nf n = true -> normal_form_eqb phi n m = true ->
  neutral_nf m = true.
Proof. destruct n, m; cbn [neutral_nf normal_form_eqb]; congruence. Qed.

Lemma neutral_nf_eqb_r phi n m :
  neutral_nf m = true -> normal_form_eqb phi n m = true ->
  neutral_nf n = true.
Proof. destruct n, m; cbn [neutral_nf normal_form_eqb]; congruence. Qed.

Definition normal_sort_index_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ (nfSort s) si | nj_type_whnf _ _ (nfSort s) si =>
      normal_sort_eqb Σ si (Sort.super s) = true
  | _ => unit
  end.

Lemma normal_derivation_sort_index {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_sort_index_property Σ j.
Proof.
  induction h; cbn [normal_sort_index_property] in *; try exact tt;
    try assumption.
  all: try (destruct nA; cbn in *; try exact tt;
    exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ (nfSort _) _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf _ _ hn) as hf;
      cbn [neutral_nf_property neutral_nf] in hf; discriminate hf end).
Qed.

Fixpoint read_normal_instance (n : normal_form) : option Instance.t :=
  match n with
  | nfNil => Some []
  | nfCons (nfUniverse u) ns =>
      option_map (cons u) (read_normal_instance ns)
  | _ => None
  end.

Lemma read_normal_instance_encode u :
  read_normal_instance (normal_instance u) = Some u.
Proof. induction u; cbn; now rw ?IHu. Qed.

Lemma read_normal_instance_decode n u :
  read_normal_instance n = Some u -> n = normal_instance u.
Proof.
  induction n in u |- *; cbn; try discriminate.
  - intros e. inversion e. reflexivity.
  - destruct n1; cbn; try discriminate.
    destruct (read_normal_instance n2) as [us|] eqn:e; cbn; try discriminate.
    intros h. inversion h; subst. cbn. f_equal. now apply IHn2.
Qed.

Definition normal_const_origin {cf : checker_flags} (Σ : global_env_ext)
    (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ _ (nfConst c ns) _
  | nj_type_whnf Γ _ (nfConst c ns) _
  | nj_neutral Γ _ (nfConst c ns) _ _ =>
      forall u, read_normal_instance ns = Some u ->
        ∑ decl, declared_constant Σ c decl ×
          typing Σ Γ (tConst c u) decl.(cst_type)@[u]
  | _ => unit
  end.

Lemma normal_derivation_const_origin {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_const_origin Σ j.
Proof.
  induction h; cbn [normal_const_origin] in *; try exact tt;
    try assumption.
  all: try (intros u eu; destruct nA; cbn in *; try discriminate eu;
    try exact tt).
  - intros u' eu. rw read_normal_instance_encode in eu.
    inversion eu; subst u'. exists decl. split; assumption.
Qed.

Definition normal_atom (n : normal_form) : option term :=
  match n with
  | nfSort s => Some (tSort s)
  | nfRel i => Some (tRel i)
  | nfConst c ns => option_map (tConst c) (read_normal_instance ns)
  | _ => None
  end.

Lemma normal_instance_eqb_spec phi u v :
  normal_form_eqb phi (normal_instance u) (normal_instance v) = true <->
  cmp_universe_instance (eq_universe phi) u v.
Proof.
  induction u as [|u us IH] in v |- *; destruct v as [|v vs]; cbn;
    try (split; intro h; [discriminate|inversion h]).
  - split; [intro; constructor|intro; reflexivity].
  - rw andb_true_iff normal_universe_eqb_spec IH.
    split; [intros [h hs]; now constructor|intro h; inversion h; auto].
Qed.

Definition neutral_atom_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral _ t n _ _ => forall a, normal_atom n = Some a -> a = t
  | _ => unit
  end.

Lemma normal_derivation_neutral_atom {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : neutral_atom_property j.
Proof.
  induction h; cbn [neutral_atom_property normal_atom] in *;
    try exact tt; try (intros ? ?; discriminate).
  - intros a ea. now inversion ea.
  - rw read_normal_instance_encode. intros a ea. now inversion ea.
  - exact IHh1.
Qed.

Definition normal_atom_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A A' s =>
      typing Σ Γ A (tSort s) × cumulSpec0 typing Σ Γ Conv A A' (tSort s)
  | nj_red_term Γ t t' A _ =>
      typing Σ Γ t A × cumulSpec0 typing Σ Γ Conv t t' A
  | nj_type Γ A n s | nj_type_whnf Γ A n s =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a (tSort s) × cumulSpec0 typing Σ Γ Conv A a (tSort s)
  | nj_normal Γ t n A _ _ | nj_normal_whnf Γ t n A _ _
  | nj_neutral Γ t n A _ =>
      forall a, normal_atom n = Some a ->
        typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv t a A
  | _ => unit
  end.

Section AtomicSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma sort_eqb_conv {Γ s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  normal_sort_eqb Σ s s' = true ->
  cumulSpec0 typing Σ Γ Conv (tSort s) (tSort s')
    (tSort (Sort.super s')).
Proof.
  intros wfΓ ws ws' e.
  apply cumul_Sort; [exact wfΓ|exact ws|exact ws'|].
  now apply normal_sort_eqb_spec.
Qed.

Lemma conv_retype_sort_eqb {Γ pb t u s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' ->
  normal_sort_eqb Σ s s' = true ->
  cumulSpec0 typing Σ Γ pb t u (tSort s') ->
  cumulSpec0 typing Σ Γ pb t u (tSort s).
Proof.
  intros wfΓ ws ws' e h.
  eapply cumul_Cumul; [exact h|apply type_Sort; [exact wfΓ|exact ws]|].
  apply sort_eqb_conv; [exact wfΓ|exact ws'|exact ws|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma typing_retype_sort_eqb {Γ t s s'} :
  wf_sort Σ s -> normal_sort_eqb Σ s s' = true ->
  typing Σ Γ t (tSort s') -> typing Σ Γ t (tSort s).
Proof.
  intros ws e h.
  pose proof (typing_wf_local h) as wfΓ.
  pose proof (typing_wf_sort wfΣ h) as ws'.
  eapply type_Cumul; [exact h|apply type_Sort; [exact wfΓ|exact ws]|].
  apply sort_eqb_conv; [exact wfΓ|exact ws'|exact ws|].
  now apply normal_sort_eqb_sym.
Qed.

Lemma normal_ctx_bridge_vass_at {Γ Δ Ξ na na' s s' A A'} :
  normal_ctx_move Σ Γ Ξ -> normal_ctx_data_eq Δ Ξ -> wf_local Σ Ξ ->
  wf_local Σ (Γ ,, vass na s A) ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  normal_sort_eqb Σ s s' = true ->
  (normal_ctx_move Σ (Γ ,, vass na s A) (Ξ ,, vass na' s A') ×
   normal_ctx_data_eq (Δ ,, vass na' s' A') (Ξ ,, vass na' s A') ×
   wf_local Σ (Ξ ,, vass na' s A'))%type.
Proof.
  intros hm he hwΞ hwL hwR er cA es.
  pose proof (All_local_env_tip hwL).2 as hjL.
  pose proof (All_local_env_tip hwR).2 as hjR.
  pose proof (typing_wf_sort wfΣ (ept_vass_typ hjL)) as ws.
  destruct hjR as [_ [sr [hR [eqsr hr]]]].
  cbn in eqsr. subst sr.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ hR) as hRΞ.
  pose proof (typing_retype_sort_eqb ws es hRΞ) as hRΞs.
  assert (hr' : isSortRel s na'.(binder_relevance)).
  { eapply leq_relevance; [|exact hr].
    apply eq_leq_sort. symmetry. now apply normal_sort_eqb_spec. }
  cbn in hjL, hR, hr, ws, hRΞs.
  assert (hjΞ : lift_typing typing Σ Ξ (j_vass_s na' A' s)).
  { split; [exact tt|].
    exists s. exact (hRΞs, (conj eq_refl hr')). }
  assert (hwΞ' : wf_local Σ (Ξ ,, vass na' s A')).
  { apply All_local_env_snoc; [exact hwΞ|].
    cbn. exact hjΞ. }
  split; [|split].
  - eapply normal_ctx_move_vass; [exact hm|exact hwL|exact er|exact cA|].
    exact (cumul_typing wfΣ _ _ _ _ _ cA).2.
  - apply normal_ctx_data_eq_snoc; [exact he|reflexivity|reflexivity].
  - exact hwΞ'.
Qed.

Lemma normal_ctx_bridge_vass {Γ Δ na na' s s' A A'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,, vass na s A) ->
  wf_local Σ (Δ ,, vass na' s' A') ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  normal_sort_eqb Σ s s' = true ->
  normal_ctx_bridge Σ (Γ ,, vass na s A) (Δ ,, vass na' s' A').
Proof.
  intros [Ξ [hm [he hwΞ]]] hwL hwR er cA es.
  exists (Ξ ,, vass na' s A').
  exact (normal_ctx_bridge_vass_at hm he hwΞ hwL hwR er cA es).
Qed.

(** The same bridge step for a let declaration.  The two bodies are only
    compared, which is what two contexts computed from compared parameters
    provide. *)
Lemma normal_ctx_bridge_vdef_at {Γ Δ Ξ na na' s s' b b' A A'} :
  normal_ctx_move Σ Γ Ξ -> normal_ctx_data_eq Δ Ξ -> wf_local Σ Ξ ->
  wf_local Σ (Γ ,, vdef na s b A) ->
  wf_local Σ (Δ ,, vdef na' s' b' A') ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv b b' A ->
  normal_sort_eqb Σ s s' = true ->
  (normal_ctx_move Σ (Γ ,, vdef na s b A) (Ξ ,, vdef na' s b' A') ×
   normal_ctx_data_eq (Δ ,, vdef na' s' b' A') (Ξ ,, vdef na' s b' A') ×
   wf_local Σ (Ξ ,, vdef na' s b' A'))%type.
Proof.
  intros hm he hwΞ hwL hwR er cA cb es.
  pose proof (All_local_env_tip hwL).2 as hjL.
  pose proof (All_local_env_tip hwR).2 as hjR.
  cbn in hjL, hjR.
  destruct hjL as [htL [sL [hAL [esL hrL]]]].
  destruct hjR as [htR [sR [hAR [esR hrR]]]].
  cbn in esL, esR, hrL, hrR. subst sL sR.
  cbn in htL, hAL, htR, hAR.
  pose proof (typing_wf_sort wfΣ hAL) as ws.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ hAR) as hARΞ.
  pose proof (normal_ctx_data_eq_typing wfΣ he hwΞ htR) as htRΞ.
  pose proof (typing_retype_sort_eqb ws es hARΞ) as hARΞs.
  assert (hr' : isSortRel s na'.(binder_relevance)).
  { eapply leq_relevance; [|exact hrR].
    apply eq_leq_sort. symmetry. now apply normal_sort_eqb_spec. }
  assert (hwΞ' : wf_local Σ (Ξ ,, vdef na' s b' A')).
  { apply All_local_env_snoc; [exact hwΞ|].
    cbn. split; [exact htRΞ|].
    exists s. exact (hARΞs, (conj eq_refl hr')). }
  split; [|split].
  - exact (normal_ctx_move_vdef wfΣ hm hwL er cb cA
      (cumul_typing wfΣ _ _ _ _ _ cA).2).
  - apply normal_ctx_data_eq_snoc; [exact he|reflexivity|reflexivity].
  - exact hwΞ'.
Qed.

Lemma normal_ctx_bridge_vdef {Γ Δ na na' s s' b b' A A'} :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,, vdef na s b A) ->
  wf_local Σ (Δ ,, vdef na' s' b' A') ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv b b' A ->
  normal_sort_eqb Σ s s' = true ->
  normal_ctx_bridge Σ (Γ ,, vdef na s b A) (Δ ,, vdef na' s' b' A').
Proof.
  intros [Ξ [hm [he hwΞ]]] hwL hwR er cA cb es.
  exists (Ξ ,, vdef na' s b' A').
  exact (normal_ctx_bridge_vdef_at hm he hwΞ hwL hwR er cA cb es).
Qed.

Lemma normal_conversion_retype_sort {Γ t u s s'} :
  typing Σ Γ t (tSort s) ->
  cumulSpec0 typing Σ Γ Conv t u (tSort s') ->
  cumulSpec0 typing Σ Γ Conv t u (tSort s).
Proof.
  intros ht hc.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hc).1 as ht'.
  exact (conversion_along_cumul_path Γ Conv t u
    (tSort s') (tSort s) (typing_unique_path wfΣ Γ t _ _ ht' ht) hc).
Qed.

Lemma normal_product_components_conv
    {Γ na na' sA sB A A' B B' S nB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA sB A' B') (tSort S).
Proof.
  intros hj hprod hB e cA cB eS.
  pose proof (deep_type_has_type Σ _ _ _ _ hB) as hBty.
  pose proof (type_Prod Σ Γ na A B sA sB hj hBty) as hcanonical.
  pose proof (typing_wf_sort wfΣ hprod) as wS.
  pose proof (typing_wf_sort wfΣ hcanonical) as wCanonical.
  eapply conv_retype_sort_eqb; [exact (typing_wf_local hprod)|exact wS|
    exact wCanonical|exact eS|].
  now apply cumul_Prod.
Qed.

(** After component congruence has produced a product with the left sorts,
    alpha conversion changes the stored sorts to the right ones. *)
Lemma normal_product_annotation_alpha
    {Γ na na' sA sA' sB sB' A B S} :
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Γ (tProd na' sA' sB' A B) (tSort S) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sA sA' = true ->
  normal_sort_eqb Σ sB sB' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A B) (tSort S).
Proof.
  intros ht hu e eA eB.
  eapply cumul_Alpha; [exact ht|exact hu|].
  constructor; [exact e|now apply normal_sort_eqb_spec|
    now apply normal_sort_eqb_spec|reflexivity|reflexivity].
Qed.

Lemma normal_product_comparison_from_components
    {Γ na na' sA sA' sB sB' A A' B B' S S' nB} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Γ (tProd na' sA' sB' A' B') (tSort S') ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sA) ->
  cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B B' (tSort sB) ->
  normal_sort_eqb Σ sA sA' = true ->
  normal_sort_eqb Σ sB sB' = true ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_sort_eqb Σ S' (Sort.sort_of_product sA' sB') = true ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S).
Proof.
  intros hj hLeft hRight hB e cA cB eA eB eS eS'.
  pose proof (normal_product_components_conv hj hLeft hB e cA cB eS) as hMid.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hMid).2 as hMidTyped.
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eS|].
    eapply normal_sort_eqb_trans.
    - exact (normal_sort_eqb_product Σ _ _ _ _ eA eB).
    - now apply normal_sort_eqb_sym. }
  pose proof (typing_retype_sort_eqb (typing_wf_sort wfΣ hLeft)
    eSS' hRight) as hRightTyped.
  eapply cumul_Trans; [exact (typing_closed_context hLeft)|exact hMid|].
  exact (normal_product_annotation_alpha hMidTyped hRightTyped eq_refl eA eB).
Qed.

Lemma normal_product_comparison_step
    {Γ Δ na na' sA sA' sB sB' A A' B B' S S' nA nA' nB nB'} :
  normal_ctx_bridge Σ Γ Δ ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  typing Σ Δ (tProd na' sA' sB' A' B') (tSort S') ->
  deep_type Σ Γ A nA sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  deep_type Σ Δ A' nA' sA' ->
  deep_type Σ (Δ ,, vass na' sA' A') B' nB' sB' ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_sort_eqb Σ S' (Sort.sort_of_product sA' sB') = true ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd na'.(binder_relevance) sA' sB' nA' nB') = true ->
  (forall Δ0 X n s, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nA n = true ->
    cumulSpec0 typing Σ Γ Conv A X (tSort sA)) ->
  (forall Δ0 X n s,
    normal_ctx_bridge Σ (Γ ,, vass na sA A) Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nB n = true ->
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B X (tSort sB)) ->
  cumulSpec0 typing Σ Γ Conv
    (tProd na sA sB A B) (tProd na' sA' sB' A' B') (tSort S).
Proof.
  intros hm hj hLeft hRight hA hB hA' hB' eS eS' e hDom hCod.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eB].
  apply andb_true_iff in e0 as [e1 eA].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (hDom Δ A' nA' sA' hm hA' eA) as cA.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB)) as hwL.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB')) as hwR.
  pose proof (normal_ctx_bridge_vass hm hwL hwR eRel cA eSA) as hm'.
  pose proof (hCod _ B' nB' sB' hm' hB' eB) as cB.
  pose proof (normal_ctx_bridge_typing wfΣ hm hRight) as hRightΓ.
  exact (normal_product_comparison_from_components hj hLeft hRightΓ hB
    eRel cA cB eSA eSB eS eS').
Qed.

Lemma normal_ind_comparison_from_args
    {Γ i u v args args' mdecl idecl S} :
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  typing Σ Γ (tInd i u args) (tSort S) ->
  normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
  cumulSpec0 typing Σ Γ Conv (tInd i u args) (tInd i v args') (tSort S).
Proof.
  intros hw hd cu cv ht eS ei ea.
  pose proof (cumul_Ind typing Σ Γ Conv i u v args args' mdecl idecl
    hw hd cu cv ei ea) as hc.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hc).1 as hCanonical.
  eapply conv_retype_sort_eqb; [exact hw|
    exact (typing_wf_sort wfΣ ht)|exact (typing_wf_sort wfΣ hCanonical)|
    exact eS|exact hc].
Qed.

Lemma normal_derivation_atom_sound j (h : normal_derivation Σ j) :
  normal_atom_sound Σ j.
Proof.
  induction h; cbn [normal_atom_sound normal_atom] in *;
    try exact tt; try (intros ? ?; discriminate).
  all: try (split; assumption).
  all: try (intros atom eAtom; inversion eAtom; subst;
    split; [assumption|now apply cumul_Refl]).
  all: try assumption.
  - intros a ea. destruct (IHh2 a ea) as [ha hc]. split; [exact ha|].
    eapply cumul_Trans; [exact (typing_closed_context IHh1.1)|exact IHh1.2|exact hc].
  - intros a ea. destruct (IHh2 a ea) as [ha hc].
    pose proof (typing_wf_sort wfΣ t) as ws.
    pose proof (typing_wf_sort wfΣ ha) as ws'.
    split.
    + exact (typing_retype_sort_eqb ws e ha).
    + exact (conv_retype_sort_eqb (typing_wf_local t) ws ws' e hc).
  - intros a ea. destruct (IHh3 a ea) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|exact IHh1.1|].
      now apply cumul_Sym.
    + eapply cumul_Cumul; [|exact IHh1.1|now apply cumul_Sym].
      eapply cumul_Trans; [exact (typing_closed_context IHh2.1)|exact IHh2.2|exact hc].
  - intros a ea.
    pose proof (normal_derivation_neutral_atom Σ _ h2 a ea) as ->.
    split; [exact t0|now apply cumul_Refl].
  - intros a ea. inversion ea; subst.
    assert (hr : typing Σ Γ (tRel i) (lift0 (S i) decl.(decl_type))).
    { apply type_Rel; [exact (typing_wf_local t)|exact e]. }
    split; [exact hr|now apply cumul_Refl].
  - rw read_normal_instance_encode. intros a ea. inversion ea; subst.
    split; [exact t|now apply cumul_Refl].
  - intros a ea. destruct (IHh1 a ea) as [ha hc]. split.
    + eapply type_Cumul; [exact ha|exact t0|exact IHh2.2].
    + eapply cumul_Cumul; [exact hc|exact t0|exact IHh2.2].
Qed.

Lemma deep_type_atom_sound Γ A n s a :
  deep_type Σ Γ A n s -> normal_atom n = Some a ->
  typing Σ Γ a (tSort s) × cumulSpec0 typing Σ Γ Conv A a (tSort s).
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

Lemma deep_normal_atom_sound Γ t n A nA s a :
  deep_normal Σ Γ t n A nA s -> normal_atom n = Some a ->
  typing Σ Γ a A × cumulSpec0 typing Σ Γ Conv t a A.
Proof. intros h. exact (normal_derivation_atom_sound _ h a). Qed.

Lemma cumulSpec_sort_eq_at_type Γ t T (ht : typing Σ Γ t T) :
  forall s s', t = tSort s -> wf_sort Σ s' -> eq_sort Σ s s' ->
    cumulSpec0 typing Σ Γ Conv t (tSort s') T.
Proof.
  induction ht; intros sAtom sAtom' eAtom wAtom eqAtom;
    try discriminate eAtom.
  - inversion eAtom; subst sAtom.
    eapply cumul_Cumul with (A := tSort (Sort.super sAtom'))
      (s := Sort.super (Sort.super s)).
    + now apply cumul_Sort.
    + apply type_Sort; [assumption|now apply wf_sort_super].
    + apply cumul_Sort; [assumption|now apply wf_sort_super|now apply wf_sort_super|].
      apply compare_sort_super'. now symmetry.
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
    exact (ept_Sort_wf hb).
  - apply andb_true_iff in he as [hname hinst].
    apply eqb_eq in hname. subst name0.
    destruct (read_normal_instance nA) as [u|] eqn:eu;
      cbn in ea; try discriminate.
    destruct (read_normal_instance nB) as [v|] eqn:ev;
      cbn in eb; try discriminate.
    inversion ea; inversion eb; subst a b.
    pose proof (read_normal_instance_decode nA u eu) as ->.
    pose proof (read_normal_instance_decode nB v ev) as ->.
    apply normal_instance_eqb_spec in hinst.
    eapply cumul_Alpha; [exact ha|exact hb|].
    constructor. exact hinst.
Qed.

Lemma deep_type_atomic_comparison_sound Γ A B nA nB s a b :
  deep_type Σ Γ A nA s -> deep_type Σ Γ B nB s ->
  normal_atom nA = Some a -> normal_atom nB = Some b ->
  normal_form_eqb Σ nA nB = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB ea eb he.
  destruct (deep_type_atom_sound _ _ _ _ _ hA ea) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eb) as [hb cb].
  pose proof (normal_atoms_eqb_sound Γ nA nB a b (tSort s)
    ha hb ea eb he) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  now apply cumul_Sym.
Qed.

Lemma deep_type_sort_comparison_sound Γ A B a b S S' :
  deep_type Σ Γ A (nfSort a) S ->
  deep_type Σ Γ B (nfSort b) S' ->
  normal_sort_eqb Σ a b = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB eAB.
  pose proof (normal_derivation_sort_index Σ _ hA) as eA.
  pose proof (normal_derivation_sort_index Σ _ hB) as eB.
  cbn [normal_sort_index_property] in eA, eB.
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super b) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    now apply normal_sort_eqb_spec. }
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eA|].
    eapply normal_sort_eqb_trans; [exact eSuper|].
    now apply normal_sort_eqb_sym. }
  destruct (deep_type_atom_sound _ _ _ _ _ hA eq_refl) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eq_refl) as [hb cb].
  pose proof (typing_wf_sort wfΣ ha) as wS.
  pose proof (typing_wf_sort wfΣ hb) as wS'.
  pose proof (typing_retype_sort_eqb wS eSS' hb) as hb'.
  pose proof (normal_atoms_eqb_sound Γ (nfSort a) (nfSort b)
    (tSort a) (tSort b) (tSort S) ha hb' eq_refl eq_refl eAB) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  apply cumul_Sym.
  exact (conv_retype_sort_eqb (typing_wf_local hb) wS wS' eSS' cb).
Qed.

Lemma deep_type_rel_comparison_sound Γ A B i j S S' :
  deep_type Σ Γ A (nfRel i) S ->
  deep_type Σ Γ B (nfRel j) S' ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e. cbn [normal_form_eqb] in e.
  apply Nat.eqb_eq in e. subst j.
  destruct (deep_type_atom_sound _ _ _ _ _ hA eq_refl) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eq_refl) as [_ cb].
  assert (cBsym : cumulSpec0 typing Σ Γ Conv (tRel i) B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort ha cBsym) as cbr.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|exact cbr].
Qed.

Lemma deep_type_const_comparison_sound Γ A B c u v S S' :
  deep_type Σ Γ A (nfConst c (normal_instance u)) S ->
  deep_type Σ Γ B (nfConst c (normal_instance v)) S' ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ eInst].
  apply normal_instance_eqb_spec in eInst.
  destruct (normal_derivation_const_origin Σ _ hA u
    (read_normal_instance_encode u)) as [declA [dA hCanonA]].
  destruct (normal_derivation_const_origin Σ _ hB v
    (read_normal_instance_encode v)) as [declB [dB hCanonB]].
  assert (heq : declA = declB).
  { unshelve eapply declared_constant_to_gen in dA; tea.
    unshelve eapply declared_constant_to_gen in dB; tea.
    eapply declared_constant_inj; eassumption. }
  subst declB.
  pose proof (ept_Const_consistent hCanonA) as [declA' [dA' cu]].
  pose proof (ept_Const_consistent hCanonB) as [declB' [dB' cv]].
  assert (ea : declA' = declA).
  { unshelve eapply declared_constant_to_gen in dA'; tea.
    unshelve eapply declared_constant_to_gen in dA; tea.
    eapply declared_constant_inj; eassumption. }
  assert (eb : declB' = declA).
  { unshelve eapply declared_constant_to_gen in dB'; tea.
    unshelve eapply declared_constant_to_gen in dA; tea.
    eapply declared_constant_inj; eassumption. }
  subst declA' declB'.
  assert (eAtomA : normal_atom (nfConst c (normal_instance u)) =
    Some (tConst c u)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (eAtomB : normal_atom (nfConst c (normal_instance v)) =
    Some (tConst c v)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (deep_type_atom_sound _ _ _ _ _ hA eAtomA) as [ha ca].
  destruct (deep_type_atom_sound _ _ _ _ _ hB eAtomB) as [_ cb].
  assert (hConst : cumulSpec0 typing Σ Γ Conv (tConst c u) (tConst c v)
    declA.(cst_type)@[u]).
  { eapply cumul_Const; [exact (typing_wf_local ha)|exact dA|
      exact cu|exact cv|exact eInst]. }
  pose proof (conversion_along_cumul_path Γ Conv (tConst c u) (tConst c v)
    _ (tSort S) (typing_unique_path wfΣ Γ (tConst c u) _ _ hCanonA ha)
    hConst) as hConstS.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hConstS).2 as hvS.
  assert (cBsym : cumulSpec0 typing Σ Γ Conv (tConst c v) B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort hvS cBsym) as cbr.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact hConstS|exact cbr].
Qed.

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

Lemma deep_red_type_comparison_sound Γ A A' B B' s :
  normal_derivation Σ (nj_red_type Γ A A' s) ->
  normal_derivation Σ (nj_red_type Γ B B' s) ->
  cumulSpec0 typing Σ Γ Conv A' B' (tSort s) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
  intros hA hB hc.
  destruct (normal_derivation_atom_sound _ hA) as [tA cA].
  destruct (normal_derivation_atom_sound _ hB) as [_ cB].
  eapply cumul_Trans; [exact (typing_closed_context tA)|exact cA|].
  eapply cumul_Trans; [exact (typing_closed_context tA)|exact hc|].
  now apply cumul_Sym.
Qed.

End AtomicSoundness.

Definition normalization_proof_sound {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ t n A _ _ => forall p, n = nfProof p ->
      typing Σ Γ t A × is_irrelevant typing Σ Γ A
  | nj_normal_whnf _ _ n _ _ _ | nj_neutral _ _ n _ _ =>
      forall p, n = nfProof p -> False
  | _ => unit
  end.

Lemma normal_derivation_proof_sound {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_proof_sound Σ j.
Proof.
  induction h; cbn [normalization_proof_sound] in *; try exact tt;
    try (intros proofNF eProof; discriminate eProof); try assumption.
  - intros proofNF eProof. exfalso. exact (IHh3 proofNF eProof).
  - intros p ep. split; [exact t0|].
    exists sProp. split; [exact (deep_type_has_type Σ Γ A nA sProp h)|reflexivity].
Qed.

Definition normalization_proof_type {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_normal Γ _ n A _ _ => forall p, n = nfProof p ->
      deep_type Σ Γ A p sProp
  | _ => unit
  end.

Lemma normal_derivation_proof_type {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_proof_type Σ j.
Proof.
  induction h; cbn [normalization_proof_type] in *; try exact tt;
    try (intros p eqp; discriminate eqp).
  - intros p eqp. exfalso.
    exact ((normal_derivation_proof_sound Σ _ h3) p eqp).
  - intros p eqp. now inversion eqp; subst.
Qed.

Lemma deep_normal_proof_comparison_sound {cf : checker_flags} Σ Γ t u A nA mA p q s s' :
  deep_normal Σ Γ t (nfProof p) A nA s ->
  deep_normal Σ Γ u (nfProof q) A mA s' ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu.
  destruct (normal_derivation_proof_sound Σ _ ht _ eq_refl) as [ht' hi].
  destruct (normal_derivation_proof_sound Σ _ hu _ eq_refl) as [hu' _].
  now apply cumul_PI.
Qed.

Lemma normal_instance_eqb_shape phi u n :
  normal_form_eqb phi (normal_instance u) n = true ->
  ∑ v, n = normal_instance v.
Proof.
  induction u as [|x xs IH] in n |- *; destruct n;
    cbn [normal_instance normal_form_eqb]; try discriminate.
  - intro h. exists []. reflexivity.
  - destruct n1; cbn [normal_form_eqb]; try discriminate.
    intro he. apply andb_true_iff in he as [_ he].
    destruct (IH n2 he) as [vs ->]. exists (universe :: vs). reflexivity.
Qed.

Lemma normal_atom_eqb_shape phi n m a :
  normal_atom n = Some a -> normal_form_eqb phi n m = true ->
  ∑ b, normal_atom m = Some b.
Proof.
  destruct n, m; cbn [normal_atom normal_form_eqb];
    intros ha he; try discriminate.
  all: try (eexists; reflexivity).
  apply andb_true_iff in he as [_ he].
  destruct (read_normal_instance n) as [u|] eqn:eu;
    cbn in ha; try discriminate.
  pose proof (read_normal_instance_decode n u eu) as ->.
  destruct (normal_instance_eqb_shape phi u m he) as [v ->].
  exists (tConst name0 v). cbn [normal_atom]. now rw read_normal_instance_encode.
Qed.

Theorem deep_type_comparison_sound_atomic
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ A B n m S S' :
  deep_type Σ Γ A n S ->
  deep_type Σ Γ B m S' ->
  normal_form_eqb Σ n m = true ->
  (∑ a, normal_atom n = Some a) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e [a ha].
  destruct (normal_atom_eqb_shape Σ n m a ha e) as [b hb].
  destruct n, m; cbn [normal_atom] in ha, hb; try discriminate;
    cbn [normal_form_eqb] in e; try discriminate.
  - exact (deep_type_rel_comparison_sound wfΣ _ _ _ _ _ _ _ hA hB e).
  - exact (deep_type_sort_comparison_sound wfΣ _ _ _ _ _ _ _ hA hB e).
  - destruct (read_normal_instance n) as [u|] eqn:eu;
      cbn in ha; try discriminate.
    destruct (read_normal_instance m) as [v|] eqn:ev;
      cbn in hb; try discriminate.
    apply read_normal_instance_decode in eu, ev. subst n m.
    apply andb_true_iff in e as [ec ei].
    apply eqb_eq in ec. subst name0.
    eapply (deep_type_const_comparison_sound wfΣ); [exact hA|exact hB|].
    cbn [normal_form_eqb]. now rw eqb_refl.
Qed.

Theorem deep_normal_comparison_sound_atomic_or_proof
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  ((∑ a, normal_atom n = Some a) + (∑ p, n = nfProof p)) ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu he [[a ha]|[p hp]].
  - destruct (normal_atom_eqb_shape Σ n m a ha he) as [b hb].
    exact (deep_normal_atomic_comparison_sound wfΣ Γ t u n m A nA mA
      s s' a b ht hu ha hb he).
  - subst n. destruct m; cbn [normal_form_eqb] in he; try discriminate.
    exact (deep_normal_proof_comparison_sound Σ Γ t u A nA mA p m s s' ht hu).
Qed.

(** A deep type derivation exposes a typed weak-head representative and the
    conversion from its source.  This certificate is used when the comparison
    must inspect constructor shape. *)
Definition type_whnf_certificate {cf : checker_flags} Σ Γ A s : Type :=
  ∑ B, whred Σ Γ A B × whnf Σ Γ B ×
    typing Σ Γ B (tSort s) ×
    cumulSpec0 typing Σ Γ Conv A B (tSort s).

Definition normalization_type_head {cf : checker_flags} Σ j : Type :=
  match j with
  | nj_red_type Γ A B s =>
      whred Σ Γ A B × whnf Σ Γ B ×
      cumulSpec0 typing Σ Γ Conv A B (tSort s)
  | nj_type Γ A _ s => type_whnf_certificate Σ Γ A s
  | _ => unit
  end.

Lemma normal_derivation_type_head {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normalization_type_head Σ j.
Proof.
  induction h; cbn [normalization_type_head] in *; try exact tt.
  - exact (h1, (h2, c)).
  - destruct IHh1 as [hr [hw hc]]. exists A'.
    exact (hr, (hw, (normal_derivation_type_sorting Σ _ h2, hc))).
Qed.

Lemma deep_type_whnf_certificate {cf : checker_flags} Σ Γ A n s :
  deep_type Σ Γ A n s -> type_whnf_certificate Σ Γ A s.
Proof. exact (normal_derivation_type_head Σ (nj_type Γ A n s)). Qed.

Lemma deep_type_reduction_certificate {cf : checker_flags} Σ Γ A n s :
  deep_type Σ Γ A n s ->
  ∑ B, normal_derivation Σ (nj_red_type Γ A B s) ×
    deep_type_whnf Σ Γ B n s.
Proof.
  intro h. unfold deep_type in h. depelim h.
  exists A'. split; assumption.
Qed.

Lemma deep_type_whnf_product_inv {cf : checker_flags}
    {Σ : global_env_ext} Γ T r sa sb nA nB S :
  deep_type_whnf Σ Γ T (nfProd r sa sb nA nB) S ->
  ∑ na A B,
    T = tProd na sa sb A B ×
    na.(binder_relevance) = r ×
    typing Σ Γ (tProd na sa sb A B) (tSort S) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ A nA sa ×
    deep_type Σ (Γ ,, vass na sa A) B nB sb.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - injection H as hr hsa hsb hnA hnB.
    subst sa sb nA nB.
    exists na, A, B. repeat split; try reflexivity; try eassumption; congruence.
  - exfalso.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hn.
    cbn [neutral_nf_property neutral_nf] in hn. discriminate hn.
Qed.

Lemma deep_type_whnf_sort_inv {cf : checker_flags}
    {Σ : global_env_ext} Γ T s S :
  deep_type_whnf Σ Γ T (nfSort s) S ->
  T = tSort s × typing Σ Γ (tSort s) (tSort S) ×
    normal_sort_eqb Σ S (Sort.super s) = true.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - injection H as <-. repeat split; try reflexivity; assumption.
  - exfalso.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hn.
    cbn [neutral_nf_property neutral_nf] in hn. discriminate hn.
Qed.

Lemma deep_type_whnf_ind_inv {cf : checker_flags}
    {Σ : global_env_ext} Γ T i nu nargs S :
  deep_type_whnf Σ Γ T (nfInd i nu nargs) S ->
  ∑ u args mdecl idecl,
    T = tInd i u args × nu = normal_instance u ×
    declared_inductive Σ i mdecl idecl ×
    typing Σ Γ (tInd i u args) (tSort S) ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h. unfold deep_type_whnf in h.
  depelim h; try discriminate.
  - injection H as hi hnu hnargs. subst.
    exists u, args, mdecl, idecl.
    split; [reflexivity|]. split; [reflexivity|].
    split; [exact d|]. split; [exact t|]. split; [exact e|exact h].
  - exfalso.
    pose proof (normal_derivation_neutral_nf Σ _ h2) as hn.
    cbn [neutral_nf_property neutral_nf] in hn. discriminate hn.
Qed.

(** A weak-head type whose form is neutral is a neutral judgment at a sort,
    up to the sort the type derivation records. *)
Lemma deep_type_whnf_neutral_inv {cf : checker_flags}
    {Σ : global_env_ext} Γ T n S :
  neutral_nf n = true ->
  deep_type_whnf Σ Γ T n S ->
  ∑ s' U,
    normal_derivation Σ (nj_neutral Γ T n (tSort s') U) ×
    normal_sort_eqb Σ S s' = true.
Proof.
  intros hn h. unfold deep_type_whnf in h.
  depelim h; cbn [neutral_nf] in hn; try discriminate hn.
  exists s', S0. split; assumption.
Qed.

Lemma normal_instance_injective u v :
  normal_instance u = normal_instance v -> u = v.
Proof.
  intro h. apply (f_equal read_normal_instance) in h.
  now rw !read_normal_instance_encode in h; inversion h.
Qed.

Lemma deep_type_ind_source {cf : checker_flags}
    {Σ : global_env_ext} Γ A i u nargs S :
  deep_type Σ Γ A (nfInd i (normal_instance u) nargs) S ->
  ∑ args mdecl idecl,
    normal_derivation Σ (nj_red_type Γ A (tInd i u args) S) ×
    declared_inductive Σ i mdecl idecl ×
    typing Σ Γ (tInd i u args) (tSort S) ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h.
  destruct (deep_type_reduction_certificate Σ Γ A _ S h) as [B [hr hw]].
  destruct (deep_type_whnf_ind_inv Γ B i (normal_instance u) nargs S hw)
    as [v [args [mdecl [idecl [-> [eu [hd [ht [e ha]]]]]]]]].
  apply normal_instance_injective in eu. subst v.
  exists args, mdecl, idecl.
  split; [exact hr|]. split; [exact hd|].
  split; [exact ht|]. split; [exact e|exact ha].
Qed.

Lemma typing_ind_origin {cf : checker_flags} {Σ : global_env_ext}
    {Γ t T} (h : typing Σ Γ t T) :
  forall i u args, t = tInd i u args ->
    ∑ md id, declared_inductive Σ i md id ×
      consistent_instance_ext Σ md.(ind_universes) u.
Proof.
  induction h; intros i0 u0 args0 eqt; try discriminate eqt.
  - noconf eqt. exists mdecl, idecl. exact (d, c).
  - exact (IHh1 _ _ _ eqt).
Qed.

Lemma typing_construct_origin {cf : checker_flags} {Σ : global_env_ext}
    {Γ t T} (h : typing Σ Γ t T) :
  forall i k u args, t = tConstruct i k u args ->
    ∑ md id cd, declared_constructor Σ (i, k) md id cd ×
      consistent_instance_ext Σ md.(ind_universes) u.
Proof.
  induction h; intros i0 k0 u0 args0 eqt; try discriminate eqt.
  - noconf eqt. exists mdecl, idecl, cdecl. exact (d, c).
  - exact (IHh1 _ _ _ _ eqt).
Qed.

Lemma deep_type_ind_source_consistent {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ A i u nargs S :
  deep_type Σ Γ A (nfInd i (normal_instance u) nargs) S ->
  ∑ args mdecl idecl,
    normal_derivation Σ (nj_red_type Γ A (tInd i u args) S) ×
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    typing Σ Γ (tInd i u args) (tSort S) ×
    normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ×
    deep_args Σ Γ args
      (List.rev (ind_telescope mdecl idecl u)) nargs.
Proof.
  intro h.
  destruct (deep_type_ind_source Γ A i u nargs S h)
    as [args [md [id [hr [hd [ht [e ha]]]]]]].
  destruct (typing_ind_origin ht i u args eq_refl)
    as [md' [id' [hd' cu]]].
  pose proof hd as hdg. pose proof hd' as hdg'.
  unshelve eapply declared_inductive_to_gen in hdg, hdg'; tea.
  destruct (declared_inductive_inj hdg hdg') as [hmd hid].
  subst md' id'.
  exists args, md, id.
  split; [exact hr|]. split; [exact hd|].
  split; [exact cu|]. split; [exact ht|].
  split; [exact e|exact ha].
Qed.

Lemma deep_type_sort_whnf_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ B s s' S S'} :
  typing Σ Γ (tSort s) (tSort S) ->
  deep_type_whnf Σ Δ B (nfSort s') S' ->
  normal_form_eqb Σ (nfSort s) (nfSort s') = true ->
  cumulSpec0 typing Σ Γ Conv (tSort s) B (tSort S).
Proof.
  intros hLeft hRight e.
  destruct (deep_type_whnf_sort_inv Δ B s' S' hRight)
    as [-> [hRight' _]].
  cbn [normal_form_eqb] in e.
  eapply (cumulSpec_sort_eq_at_type wfΣ); [exact hLeft|reflexivity| |].
  - exact (ept_Sort_wf hRight').
  - now apply normal_sort_eqb_spec.
Qed.

Lemma deep_type_product_whnf_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ na sA sB A B S nA nB T r sa sb mA mB S'} :
  normal_ctx_bridge Σ Γ Δ ->
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  typing Σ Γ (tProd na sA sB A B) (tSort S) ->
  deep_type Σ Γ A nA sA ->
  deep_type Σ (Γ ,, vass na sA A) B nB sB ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  deep_type_whnf Σ Δ T (nfProd r sa sb mA mB) S' ->
  normal_form_eqb Σ (nfProd na.(binder_relevance) sA sB nA nB)
    (nfProd r sa sb mA mB) = true ->
  (forall Δ0 X n s, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nA n = true ->
    cumulSpec0 typing Σ Γ Conv A X (tSort sA)) ->
  (forall Δ0 X n s,
    normal_ctx_bridge Σ (Γ ,, vass na sA A) Δ0 ->
    deep_type Σ Δ0 X n s -> normal_form_eqb Σ nB n = true ->
    cumulSpec0 typing Σ (Γ ,, vass na sA A) Conv B X (tSort sB)) ->
  cumulSpec0 typing Σ Γ Conv (tProd na sA sB A B) T (tSort S).
Proof.
  intros hm hj hLeft hA hB eS hRight e hDom hCod.
  destruct (deep_type_whnf_product_inv Δ T r sa sb mA mB S' hRight)
    as [na' [A' [B' [-> [er [hRight' [eS' [hA' hB']]]]]]]].
  eapply (normal_product_comparison_step wfΣ hm hj hLeft hRight'
    hA hB hA' hB' eS eS'); [|exact hDom|exact hCod].
  now rw er.
Qed.

Lemma deep_type_reduction_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ A A' B n m S S'} :
  normal_ctx_bridge Σ Γ Δ ->
  normal_derivation Σ (nj_red_type Γ A A' S) ->
  deep_type_whnf Σ Γ A' n S ->
  deep_type Σ Δ B m S' ->
  normal_form_eqb Σ n m = true ->
  (forall Δ0 X p R, normal_ctx_bridge Σ Γ Δ0 ->
    deep_type_whnf Σ Δ0 X p R -> normal_form_eqb Σ n p = true ->
    cumulSpec0 typing Σ Γ Conv A' X (tSort S)) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hRed hA' hB e hWhnf.
  unfold deep_type in hB. depelim hB.
  pose proof (hWhnf Δ A'0 m S' hm hB2 e) as cA'B'.
  destruct (normal_derivation_atom_sound wfΣ _ hRed) as [hAT cAA'].
  destruct (normal_derivation_atom_sound wfΣ _ hB1) as [_ cBB'].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA'B').2 as hB'Γ.
  assert (cB'B : cumulSpec0 typing Σ Γ Conv A'0 B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hB'Γ cB'B) as cB'Br.
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cA'B'|exact cB'Br].
Qed.

(** The inductive congruence consumes a relation between the two complete
    argument spines.  Their recursive comparison is a separate mutual
    obligation because arguments are terms at dependent types. *)
Lemma normal_ind_reduction_comparison_from_args
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ A B i u v S S' mdecl idecl args args'} :
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  normal_sort_eqb Σ S idecl.(ind_sort)@[u] = true ->
  normal_derivation Σ (nj_red_type Γ A (tInd i u args) S) ->
  normal_derivation Σ (nj_red_type Γ B (tInd i v args') S') ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  cumul_ctx_inst (fun Γ t u A => cumulSpec0 typing Σ Γ Conv t u A)
    Γ args args' (List.rev (ind_telescope mdecl idecl u)) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hd cu cv eS hRedA hRedB ei ea.
  apply normal_instance_eqb_spec in ei.
  pose proof (normal_derivation_atom_sound wfΣ _ hRedA) as [hAT cAA'].
  pose proof (normal_derivation_atom_sound wfΣ _ hRedB) as [_ cBB'].
  pose proof (cumul_typing wfΣ _ _ _ _ _ cAA').2 as hA'T.
  pose proof (normal_ind_comparison_from_args wfΣ
    (typing_wf_local hAT) hd cu cv hA'T eS ei ea) as cA'B'.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA'B').2 as hB'T.
  assert (cB'B : cumulSpec0 typing Σ Γ Conv (tInd i v args') B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hB'T cB'B) as cB'Br.
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cA'B'|exact cB'Br].
Qed.

Definition normal_args_nil_property
    (j : normalization_judgment) : Type :=
  match j with
  | nj_args _ args _ n => args = [] -> n = nfNil
  | _ => unit
  end.

Lemma normal_derivation_args_nil {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_args_nil_property j.
Proof.
  induction h; cbn [normal_args_nil_property] in *; try exact tt.
  - intro e. reflexivity.
  - intro e. discriminate e.
  - exact IHh.
Qed.

Lemma deep_args_nil_form {cf : checker_flags} Σ Γ Δ n :
  deep_args Σ Γ [] Δ n -> n = nfNil.
Proof. intro h. exact (normal_derivation_args_nil Σ _ h eq_refl). Qed.

Definition normal_args_nil_inv_property (j : normalization_judgment) : Type :=
  match j with
  | nj_args _ args _ n => n = nfNil -> args = []
  | _ => unit
  end.

Lemma normal_derivation_args_nil_inv {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_args_nil_inv_property j.
Proof.
  induction h; cbn [normal_args_nil_inv_property] in *; try exact tt.
  - intro e. reflexivity.
  - intro e. discriminate e.
  - exact IHh.
Qed.

Lemma deep_args_nil_args {cf : checker_flags} Σ Γ args Δ :
  deep_args Σ Γ args Δ nfNil -> args = [].
Proof. intro h. exact (normal_derivation_args_nil_inv Σ _ h eq_refl). Qed.

Lemma cumul_ctx_inst_empty {cf : checker_flags} {Σ : global_env_ext}
    Γ Δ :
  ctx_inst (typing Σ) Γ [] Δ ->
  cumul_ctx_inst (fun Γ t u T => cumulSpec0 typing Σ Γ Conv t u T)
    Γ [] [] Δ.
Proof.
  intro h. depind h.
  - constructor.
  - constructor. exact IHh.
Qed.

Definition normal_args_cons_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_args Γ args _ n =>
      forall a rest, args = a :: rest ->
        ∑ na nrest A nA s Ξ,
          n = nfCons na nrest ×
          deep_type Σ Γ A nA s ×
          deep_normal Σ Γ a na A nA s ×
          deep_args Σ Γ rest Ξ nrest
  | _ => unit
  end.

Lemma normal_derivation_args_cons {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_args_cons_property Σ j.
Proof.
  induction h; cbn [normal_args_cons_property] in *; try exact tt.
  - intros a rest e. discriminate e.
  - intros a0 rest e. injection e as <- <-.
    exists na', nargs, A, nA, s, (subst_telescope [a] 0 Δ).
    split; [reflexivity|]. split; [exact h1|].
    split; [exact h2|exact h3].
  - exact IHh.
Qed.

Lemma deep_args_cons_inv {cf : checker_flags} Σ Γ a rest Δ n :
  deep_args Σ Γ (a :: rest) Δ n ->
  ∑ na nrest A nA s Ξ,
    n = nfCons na nrest ×
    deep_type Σ Γ A nA s ×
    deep_normal Σ Γ a na A nA s ×
    deep_args Σ Γ rest Ξ nrest.
Proof. intro h. exact (normal_derivation_args_cons Σ _ h a rest eq_refl). Qed.

Definition normal_arg_pair {cf : checker_flags}
    (Σ : global_env_ext) (Γ : context) (a b : term) : Type :=
  ∑ A B na nb nA nB sa sb,
    deep_normal Σ Γ a na A nA sa ×
    deep_normal Σ Γ b nb B nB sb ×
    normal_form_eqb Σ na nb = true.

Definition NormalArgPairSound {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ a b T, normal_arg_pair Σ Γ a b ->
    typing Σ Γ a T -> cumulSpec0 typing Σ Γ Conv a b T.

Lemma deep_normal_common_atom_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B n m nA mA sa sb atom T :
  deep_normal Σ Γ t n A nA sa ->
  deep_normal Σ Γ u m B mA sb ->
  normal_atom n = Some atom -> normal_atom m = Some atom ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu en em hT.
  destruct (deep_normal_atom_sound wfΣ Γ t n A nA sa atom ht en)
    as [hAtomA cta].
  destruct (deep_normal_atom_sound wfΣ Γ u m B mA sb atom hu em)
    as [hAtomB cua].
  pose proof (cumul_typing wfΣ _ _ _ _ _ cta).1 as htA.
  pose proof (conversion_along_cumul_path Γ Conv t atom A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ctaT).2 as hAtomT.
  pose proof (conversion_along_cumul_path Γ Conv u atom B T
    (typing_unique_path wfΣ Γ atom B T hAtomB hAtomT) cua) as cuaT.
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  now apply cumul_Sym.
Qed.

Lemma deep_normal_common_atom_context_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B n m nA mA sa sb atom T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA sa ->
  deep_normal Σ Δ u m B mA sb ->
  normal_atom n = Some atom -> normal_atom m = Some atom ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hm ht hu en em hT.
  destruct (deep_normal_atom_sound wfΣ Γ t n A nA sa atom ht en)
    as [hAtomA cta].
  destruct (deep_normal_atom_sound wfΣ Δ u m B mA sb atom hu em)
    as [hAtomB cua].
  pose proof (normal_ctx_bridge_typing wfΣ hm hAtomB) as hAtomBΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cua) as cuaΓ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cta).1 as htA.
  pose proof (conversion_along_cumul_path Γ Conv t atom A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ctaT).2 as hAtomT.
  pose proof (conversion_along_cumul_path Γ Conv u atom B T
    (typing_unique_path wfΣ Γ atom B T hAtomBΓ hAtomT) cuaΓ) as cuaT.
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  now apply cumul_Sym.
Qed.

Lemma deep_normal_rel_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B nA mA sa sb i j T :
  deep_normal Σ Γ t (nfRel i) A nA sa ->
  deep_normal Σ Γ u (nfRel j) B mA sb ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu e hT.
  cbn [normal_form_eqb] in e. apply Nat.eqb_eq in e. subst j.
  eapply (deep_normal_common_atom_retype wfΣ Γ t u A B
    (nfRel i) (nfRel i) nA mA sa sb (tRel i) T);
    [exact ht|exact hu|reflexivity|reflexivity|exact hT].
Qed.

Lemma deep_normal_rel_context_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B nA mA sa sb i j T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfRel i) A nA sa ->
  deep_normal Σ Δ u (nfRel j) B mA sb ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hm ht hu e hT.
  cbn [normal_form_eqb] in e. apply Nat.eqb_eq in e. subst j.
  eapply (deep_normal_common_atom_context_retype wfΣ Γ Δ t u A B
    (nfRel i) (nfRel i) nA mA sa sb (tRel i) T);
    [exact hm|exact ht|exact hu|reflexivity|reflexivity|exact hT].
Qed.

Lemma deep_normal_sort_context_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B nA mA sa sb s s' T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfSort s) A nA sa ->
  deep_normal Σ Δ u (nfSort s') B mA sb ->
  normal_form_eqb Σ (nfSort s) (nfSort s') = true ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hm ht hu e hT.
  destruct (deep_normal_atom_sound wfΣ Γ t (nfSort s) A nA sa
    (tSort s) ht eq_refl) as [hSortA cta].
  destruct (deep_normal_atom_sound wfΣ Δ u (nfSort s') B mA sb
    (tSort s') hu eq_refl) as [hSortB cua].
  pose proof (normal_ctx_bridge_typing wfΣ hm hSortB) as hSortBΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cua) as cuaΓ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cta).1 as htA.
  pose proof (conversion_along_cumul_path Γ Conv t (tSort s) A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ctaT).2 as hSortT.
  cbn [normal_form_eqb] in e. apply normal_sort_eqb_spec in e.
  pose proof (cumulSpec_sort_eq_at_type wfΣ Γ (tSort s) T hSortT
    s s' eq_refl (ept_Sort_wf hSortBΓ) e) as cSort.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cSort).2 as hSort'T.
  pose proof (conversion_along_cumul_path Γ Conv u (tSort s') B T
    (typing_unique_path wfΣ Γ (tSort s') B T hSortBΓ hSort'T) cuaΓ)
    as cuaT.
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact cSort|].
  now apply cumul_Sym.
Qed.

Lemma deep_normal_sort_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B nA mA sa sb s s' T :
  deep_normal Σ Γ t (nfSort s) A nA sa ->
  deep_normal Σ Γ u (nfSort s') B mA sb ->
  normal_form_eqb Σ (nfSort s) (nfSort s') = true ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu e hT.
  destruct (deep_normal_atom_sound wfΣ Γ t (nfSort s) A nA sa
    (tSort s) ht eq_refl) as [hSortA cta].
  destruct (deep_normal_atom_sound wfΣ Γ u (nfSort s') B mA sb
    (tSort s') hu eq_refl) as [hSortB cua].
  pose proof (cumul_typing wfΣ _ _ _ _ _ cta).1 as htA.
  pose proof (conversion_along_cumul_path Γ Conv t (tSort s) A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ctaT).2 as hSortT.
  cbn [normal_form_eqb] in e.
  apply normal_sort_eqb_spec in e.
  pose proof (cumulSpec_sort_eq_at_type wfΣ Γ (tSort s) T hSortT
    s s' eq_refl (ept_Sort_wf hSortB) e)
    as cSort.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cSort).2 as hSort'T.
  pose proof (conversion_along_cumul_path Γ Conv u (tSort s') B T
    (typing_unique_path wfΣ Γ (tSort s') B T hSortB hSort'T) cua) as cuaT.
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact cSort|].
  now apply cumul_Sym.
Qed.

Lemma deep_normal_const_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t w A B nA mA sa sb c u v T :
  deep_normal Σ Γ t (nfConst c (normal_instance u)) A nA sa ->
  deep_normal Σ Γ w (nfConst c (normal_instance v)) B mA sb ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t w T.
Proof.
  intros ht hw e hT.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ ei].
  apply normal_instance_eqb_spec in ei.
  assert (eu : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (ev : normal_atom (nfConst c (normal_instance v)) = Some (tConst c v))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (deep_normal_atom_sound wfΣ Γ t _ A nA sa (tConst c u) ht eu)
    as [hConstA cta].
  destruct (deep_normal_atom_sound wfΣ Γ w _ B mA sb (tConst c v) hw ev)
    as [hConstB cwb].
  destruct (ept_Const_consistent hConstA) as [declA [hdA cu]].
  destruct (ept_Const_consistent hConstB) as [declB [hdB cv]].
  pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_constant_to_gen in hdAg, hdBg; tea.
  pose proof (declared_constant_inj declA declB hdAg hdBg) as eqd.
  subst declB.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cta).1 as htA.
  pose proof (conversion_along_cumul_path Γ Conv t (tConst c u) A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ctaT).2 as hConstT.
  assert (cConst : cumulSpec0 typing Σ Γ Conv
      (tConst c u) (tConst c v) declA.(cst_type)@[u]).
  { eapply cumul_Const; [exact (typing_wf_local hConstT)|exact hdA|
      exact cu|exact cv|exact ei]. }
  pose proof (conversion_along_cumul_path Γ Conv (tConst c u)
    (tConst c v) _ T
    (typing_unique_path wfΣ Γ (tConst c u) _ T
      (cumul_typing wfΣ _ _ _ _ _ cConst).1 hConstT) cConst) as cConstT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cConstT).2 as hConstVT.
  pose proof (conversion_along_cumul_path Γ Conv w (tConst c v) B T
    (typing_unique_path wfΣ Γ (tConst c v) B T hConstB hConstVT) cwb) as cwbT.
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact cConstT|].
  now apply cumul_Sym.
Qed.

Lemma deep_normal_const_context_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t w A B nA mA sa sb c u v T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfConst c (normal_instance u)) A nA sa ->
  deep_normal Σ Δ w (nfConst c (normal_instance v)) B mA sb ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t w T.
Proof.
  intros hm ht hw e hT.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ ei].
  apply normal_instance_eqb_spec in ei.
  assert (eu : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (ev : normal_atom (nfConst c (normal_instance v)) = Some (tConst c v))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (deep_normal_atom_sound wfΣ Γ t _ A nA sa (tConst c u) ht eu)
    as [hConstA cta].
  destruct (deep_normal_atom_sound wfΣ Δ w _ B mA sb (tConst c v) hw ev)
    as [hConstB cwb].
  destruct (ept_Const_consistent hConstA) as [declA [hdA cu]].
  destruct (ept_Const_consistent hConstB) as [declB [hdB cv]].
  pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_constant_to_gen in hdAg, hdBg; tea.
  pose proof (declared_constant_inj declA declB hdAg hdBg) as eqd.
  subst declB.
  pose proof (normal_ctx_bridge_typing wfΣ hm hConstB) as hConstBΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cwb) as cwbΓ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cta).1 as htA.
  pose proof (conversion_along_cumul_path Γ Conv t (tConst c u) A T
    (typing_unique_path wfΣ Γ t A T htA hT) cta) as ctaT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ ctaT).2 as hConstT.
  assert (cConst : cumulSpec0 typing Σ Γ Conv
      (tConst c u) (tConst c v) declA.(cst_type)@[u]).
  { eapply cumul_Const; [exact (typing_wf_local hConstT)|exact hdA|
      exact cu|exact cv|exact ei]. }
  pose proof (conversion_along_cumul_path Γ Conv (tConst c u)
    (tConst c v) _ T
    (typing_unique_path wfΣ Γ (tConst c u) _ T
      (cumul_typing wfΣ _ _ _ _ _ cConst).1 hConstT) cConst) as cConstT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cConstT).2 as hConstVT.
  pose proof (conversion_along_cumul_path Γ Conv w (tConst c v) B T
    (typing_unique_path wfΣ Γ (tConst c v) B T hConstBΓ hConstVT) cwbΓ)
    as cwbT.
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact ctaT|].
  eapply cumul_Trans; [exact (typing_closed_context hT)|exact cConstT|].
  now apply cumul_Sym.
Qed.

Theorem deep_normal_atomic_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t w A B n m nA mA sa sb T :
  deep_normal Σ Γ t n A nA sa ->
  deep_normal Σ Γ w m B mA sb ->
  normal_form_eqb Σ n m = true ->
  (∑ atom, normal_atom n = Some atom) ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t w T.
Proof.
  intros ht hw e [atom ha] hT.
  destruct (normal_atom_eqb_shape Σ n m atom ha e) as [atom' hb].
  destruct n, m; cbn [normal_atom] in ha, hb; try discriminate;
    cbn [normal_form_eqb] in e; try discriminate.
  - eapply (deep_normal_rel_retype wfΣ); eassumption.
  - eapply (deep_normal_sort_retype wfΣ); eassumption.
  - destruct (read_normal_instance n) as [u|] eqn:eu;
      cbn in ha; try discriminate.
    destruct (read_normal_instance m) as [v|] eqn:ev;
      cbn in hb; try discriminate.
    apply read_normal_instance_decode in eu, ev. subst n m.
    apply andb_true_iff in e as [ec ei].
    apply eqb_eq in ec. subst name0.
    eapply (deep_normal_const_retype wfΣ); [exact ht|exact hw| |exact hT].
    cbn [normal_form_eqb]. now rw eqb_refl.
Qed.

Theorem deep_normal_atomic_context_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t w A B n m nA mA sa sb T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA sa ->
  deep_normal Σ Δ w m B mA sb ->
  normal_form_eqb Σ n m = true ->
  (∑ atom, normal_atom n = Some atom) ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t w T.
Proof.
  intros hm ht hw e [atom ha] hT.
  destruct (normal_atom_eqb_shape Σ n m atom ha e) as [atom' hb].
  destruct n, m; cbn [normal_atom] in ha, hb; try discriminate;
    cbn [normal_form_eqb] in e; try discriminate.
  - eapply (deep_normal_rel_context_retype wfΣ); eassumption.
  - eapply (deep_normal_sort_context_retype wfΣ); eassumption.
  - destruct (read_normal_instance n) as [u|] eqn:eu;
      cbn in ha; try discriminate.
    destruct (read_normal_instance m) as [v|] eqn:ev;
      cbn in hb; try discriminate.
    apply read_normal_instance_decode in eu, ev. subst n m.
    apply andb_true_iff in e as [ec ei].
    apply eqb_eq in ec. subst name0.
    eapply (deep_normal_const_context_retype wfΣ);
      [exact hm|exact ht|exact hw| |exact hT].
    cbn [normal_form_eqb]. now rw eqb_refl.
Qed.

Lemma deep_normal_proof_retype_of_type_conv {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B p q nA mA sa sb T :
  deep_normal Σ Γ t (nfProof p) A nA sa ->
  deep_normal Σ Γ u (nfProof q) B mA sb ->
  cumulSpec0 typing Σ Γ Conv A B (tSort sProp) ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu cAB hT.
  pose proof (normal_derivation_proof_type Σ _ ht p eq_refl) as hA.
  destruct (normal_derivation_proof_sound Σ _ ht p eq_refl) as [htA hiA].
  destruct (normal_derivation_proof_sound Σ _ hu q eq_refl) as [huB hiB].
  assert (huA : typing Σ Γ u A).
  { eapply type_Cumul; [exact huB|
      exact (deep_type_has_type Σ Γ A p sProp hA)|].
    now apply cumul_Sym. }
  assert (cProof : cumulSpec0 typing Σ Γ Conv t u A)
    by now apply cumul_PI.
  exact (conversion_along_cumul_path Γ Conv t u A T
    (typing_unique_path wfΣ Γ t A T htA hT) cProof).
Qed.

Theorem deep_normal_proof_retype_atomic_type {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B p q nA mA sa sb T :
  deep_normal Σ Γ t (nfProof p) A nA sa ->
  deep_normal Σ Γ u (nfProof q) B mA sb ->
  normal_form_eqb Σ p q = true ->
  (∑ atom, normal_atom p = Some atom) ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu e ha hT.
  pose proof (normal_derivation_proof_type Σ _ ht p eq_refl) as hA.
  pose proof (normal_derivation_proof_type Σ _ hu q eq_refl) as hB.
  pose proof (deep_type_comparison_sound_atomic wfΣ Γ A B p q
    sProp sProp hA hB e ha) as cAB.
  exact (deep_normal_proof_retype_of_type_conv wfΣ Γ t u A B p q
    nA mA sa sb T ht hu cAB hT).
Qed.

(** Both sides of a comparison are first reduced to a weak head, each in its
    own context.  Once the two reducts are related at the left one's type, the
    typings carried by the reduction certificates move the conversion back to
    the sources and then to whatever type the caller holds. *)
Lemma deep_normal_context_conversion_of_reducts
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t w t' w' TL TR T s s' :
  normal_ctx_bridge Σ Γ Δ ->
  normal_derivation Σ (nj_red_term Γ t t' TL s) ->
  normal_derivation Σ (nj_red_term Δ w w' TR s') ->
  cumulSpec0 typing Σ Γ Conv t' w' TL ->
  typing Σ Γ t T ->
  cumulSpec0 typing Σ Γ Conv t w T.
Proof.
  intros hm hrT hrW cMid hT.
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htTL cT].
  destruct (normal_derivation_atom_sound wfΣ _ hrW) as [hwTR cW].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cW) as cWΓ.
  pose proof (cumul_Trans typing Σ Γ Conv t t' w' TL
    (typing_closed_context htTL) cT cMid) as cTW'.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cTW').2 as hw'TL.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cWΓ).2 as hw'TR.
  pose proof (conversion_along_cumul_path Γ Conv w w' TR TL
    (typing_unique_path wfΣ Γ w' TR TL hw'TR hw'TL) cWΓ) as cWTL.
  pose proof (cumul_Trans typing Σ Γ Conv t w' w TL
    (typing_closed_context htTL) cTW'
    (cumul_Sym typing Σ Γ Conv w w' TL cWTL)) as cTWTL.
  exact (conversion_along_cumul_path Γ Conv t w TL T
    (typing_unique_path wfΣ Γ t TL T htTL hT) cTWTL).
Qed.

Fixpoint atomic_arg_forms (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons head tail =>
      (∑ atom, normal_atom head = Some atom) × atomic_arg_forms tail
  | _ => Empty_set
  end.

(** An argument of a spine is compared against its counterpart under the
    comparison soundness of its own normal form, so a spine may hold any form
    for which that is established rather than only atoms. *)
Fixpoint args_comparison_sound {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons head tail =>
      DeepNormalContextComparisonAt Σ head × args_comparison_sound Σ tail
  | _ => Empty_set
  end.

Definition normal_sound_arg_pair {cf : checker_flags}
    (Σ : global_env_ext) (Γ Δ : context) (a b : term) : Type :=
  ∑ A B na nb nA nB sa sb,
    deep_normal Σ Γ a na A nA sa ×
    deep_normal Σ Δ b nb B nB sb ×
    normal_form_eqb Σ na nb = true ×
    DeepNormalContextComparisonAt Σ na.

Lemma deep_args_sound_pairwise {cf : checker_flags}
    Σ Γ Δ args args' Ξ Ξ' n m :
  deep_args Σ Γ args Ξ n ->
  deep_args Σ Δ args' Ξ' m ->
  normal_form_eqb Σ n m = true ->
  args_comparison_sound Σ n ->
  All2 (normal_sound_arg_pair Σ Γ Δ) args args'.
Proof.
  induction args as [|a rest ih] in args', Ξ, Ξ', n, m |- *;
    intros hn hm e hat; destruct args' as [|b rest'].
  - constructor.
  - pose proof (deep_args_nil_form Σ Γ Ξ n hn) as ->.
    destruct (deep_args_cons_inv Σ Δ b rest' Ξ' m hm)
      as [nb [mb [B [mB [sb [Θ [-> _]]]]]]].
    discriminate e.
  - pose proof (deep_args_nil_form Σ Δ Ξ' m hm) as ->.
    destruct (deep_args_cons_inv Σ Γ a rest Ξ n hn)
      as [na [ma [A [nA [sa [Θ [-> _]]]]]]].
    discriminate e.
  - destruct (deep_args_cons_inv Σ Γ a rest Ξ n hn)
      as [na [nrest [A [nA [sa [Θ [-> [_ [ha hrest]]]]]]]]].
    destruct (deep_args_cons_inv Σ Δ b rest' Ξ' m hm)
      as [nb [mrest [B [nB [sb [Θ' [-> [_ [hb hrest']]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [eh et].
    cbn [args_comparison_sound] in hat. destruct hat as [hat hatrest].
    constructor.
    + exists A, B, na, nb, nA, nB, sa, sb.
      exact (ha, (hb, (eh, hat))).
    + exact (ih rest' Θ Θ' nrest mrest hrest hrest' et hatrest).
Qed.

Lemma normal_sound_arg_pair_sound {cf : checker_flags}
    {Σ : global_env_ext} Γ Δ a b T :
  normal_ctx_bridge Σ Γ Δ ->
  normal_sound_arg_pair Σ Γ Δ a b ->
  typing Σ Γ a T -> cumulSpec0 typing Σ Γ Conv a b T.
Proof.
  intros hm [A [B [na [nb [nA [nB [sa [sb [ha [hb [e hsound]]]]]]]]]]] hT.
  exact (hsound Γ Δ a b A B nb nA nB sa sb T hm ha hb e hT).
Qed.

(** Atomic arguments are the special case that carries no comparison evidence
    of its own, since an atom is compared by retyping. *)
Lemma atomic_args_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  atomic_arg_forms n -> args_comparison_sound Σ n.
Proof.
  induction n; intro hat; cbn [atomic_arg_forms] in hat;
    try solve [destruct hat]; cbn [args_comparison_sound]; [exact tt|].
  destruct hat as [hat hrest]. split; [|exact (IHn2 hrest)].
  intros Γ Δ t w A B m nA mA sa sb T hm ht hw e hT.
  exact (deep_normal_atomic_context_retype wfΣ Γ Δ t w A B n1 m nA mA
    sa sb T hm ht hw e hat hT).
Qed.

Lemma deep_args_pairwise {cf : checker_flags} Σ Γ args args' Δ Δ' n m :
  deep_args Σ Γ args Δ n ->
  deep_args Σ Γ args' Δ' m ->
  normal_form_eqb Σ n m = true ->
  All2 (normal_arg_pair Σ Γ) args args'.
Proof.
  induction args as [|a rest ih] in args', Δ, Δ', n, m |- *;
    intros hn hm e; destruct args' as [|b rest'].
  - constructor.
  - pose proof (deep_args_nil_form Σ Γ Δ n hn) as ->.
    destruct (deep_args_cons_inv Σ Γ b rest' Δ' m hm)
      as [nb [mb [B [mB [sb [Ξ [-> _]]]]]]].
    discriminate e.
  - pose proof (deep_args_nil_form Σ Γ Δ' m hm) as ->.
    destruct (deep_args_cons_inv Σ Γ a rest Δ n hn)
      as [na [ma [A [nA [sa [Ξ [-> _]]]]]]].
    discriminate e.
  - destruct (deep_args_cons_inv Σ Γ a rest Δ n hn)
      as [na [nrest [A [nA [sa [Ξ [-> [_ [ha hrest]]]]]]]]].
    destruct (deep_args_cons_inv Σ Γ b rest' Δ' m hm)
      as [nb [mrest [B [nB [sb [Ξ' [-> [_ [hb hrest']]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [eh et].
    constructor.
    + exists A, B, na, nb, nA, nB, sa, sb.
      exact (ha, (hb, eh)).
    + exact (ih rest' Ξ Ξ' nrest mrest hrest hrest' et).
Qed.

Lemma cumul_ctx_inst_of_normal_arg_pairs {cf : checker_flags}
    {Σ : global_env_ext} Γ args args' Δ :
  ctx_inst (typing Σ) Γ args Δ ->
  All2 (normal_arg_pair Σ Γ) args args' ->
  (forall a b T, normal_arg_pair Σ Γ a b ->
    typing Σ Γ a T -> cumulSpec0 typing Σ Γ Conv a b T) ->
  cumul_ctx_inst (fun Γ t u T => cumulSpec0 typing Σ Γ Conv t u T)
    Γ args args' Δ.
Proof.
  intros hc hp hs. induction hc in args' , hp |- *.
  - depelim hp. constructor.
  - depelim hp. constructor.
    + eapply hs; eassumption.
    + exact (IHhc _ hp).
  - constructor. exact (IHhc _ hp).
Qed.

(** The same walk, carrying the typing of both endpoints.  The subslet
    construction behind the projection rules needs the right instantiation to
    be typed, not only related to the left one. *)
Lemma cumul_ctx_inst_typed_of_sound_arg_pairs {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ args args' Ξ :
  normal_ctx_bridge Σ Γ Δ ->
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (normal_sound_arg_pair Σ Γ Δ) args args' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' Ξ.
Proof.
  intros hm hc hp. induction hc in args', hp |- *.
  - depelim hp. constructor.
  - depelim hp. constructor.
    + pose proof (normal_sound_arg_pair_sound Γ Δ i y t hm n t0) as hconv.
      exact (hconv, (t0, (cumul_typing wfΣ _ _ _ _ _ hconv).2)).
    + exact (IHhc _ hp).
  - constructor. exact (IHhc _ hp).
Qed.

Lemma cumul_ctx_inst_of_sound_arg_pairs {cf : checker_flags}
    {Σ : global_env_ext} Γ Δ args args' Ξ :
  normal_ctx_bridge Σ Γ Δ ->
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (normal_sound_arg_pair Σ Γ Δ) args args' ->
  cumul_ctx_inst (fun Γ t u T => cumulSpec0 typing Σ Γ Conv t u T)
    Γ args args' Ξ.
Proof.
  intros hm hc hp. induction hc in args', hp |- *.
  - depelim hp. constructor.
  - depelim hp. constructor.
    + eapply (normal_sound_arg_pair_sound Γ Δ); eassumption.
    + exact (IHhc _ hp).
  - constructor. exact (IHhc _ hp).
Qed.

Lemma normal_constructor_args_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ i k u v args args' mdecl idecl cdecl n m :
  wf_local Σ Γ ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) n ->
  deep_args Σ Δ args' (List.rev (cstr_telescope i mdecl cdecl v)) m ->
  normal_form_eqb Σ n m = true ->
  args_comparison_sound Σ n ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i mdecl cdecl u args).
Proof.
  intros hw hm hd cu cv ei ha hb en hat.
  apply normal_instance_eqb_spec in ei.
  eapply cumul_Construct; [exact hw|exact hd|exact cu|exact cv|exact ei|].
  exact (cumul_ctx_inst_of_sound_arg_pairs Γ Δ args args'
    (List.rev (cstr_telescope i mdecl cdecl u)) hm
    (normal_derivation_typing Σ _ ha)
    (deep_args_sound_pairwise Σ Γ Δ args args' _ _ n m ha hb en hat)).
Qed.

Theorem normal_constructor_args_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ i k u v args args' mdecl idecl cdecl n m A :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  typing Σ Γ (tConstruct i k u args) A ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) n ->
  deep_args Σ Δ args' (List.rev (cstr_telescope i mdecl cdecl v)) m ->
  normal_form_eqb Σ n m = true ->
  args_comparison_sound Σ n ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i k v args') A.
Proof.
  intros hm hd cu cv ht ei ha hb en hat.
  pose proof (normal_constructor_args_sound wfΣ Γ Δ i k u v
    args args' mdecl idecl cdecl n m (typing_wf_local ht) hm
    hd cu cv ei ha hb en hat) as hc.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hc).1 as hCanonical.
  exact (conversion_along_cumul_path Γ Conv
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i mdecl cdecl u args) A
    (typing_unique_path wfΣ Γ _ _ _ hCanonical ht) hc).
Qed.

Theorem normal_constructor_comparison_step {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ i k u v args args' mdecl idecl cdecl n m A :
  NormalArgPairSound Σ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) v ->
  typing Σ Γ (tConstruct i k u args) A ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  deep_args Σ Γ args (List.rev (cstr_telescope i mdecl cdecl u)) n ->
  deep_args Σ Γ args' (List.rev (cstr_telescope i mdecl cdecl v)) m ->
  normal_form_eqb Σ n m = true ->
  cumulSpec0 typing Σ Γ Conv
    (tConstruct i k u args) (tConstruct i k v args') A.
Proof.
  intros hPair hd cu cv ht ei ha hb en.
  apply normal_instance_eqb_spec in ei.
  pose proof (cumul_ctx_inst_of_normal_arg_pairs Γ args args'
    (List.rev (cstr_telescope i mdecl cdecl u))
    (normal_derivation_typing Σ _ ha)
    (deep_args_pairwise Σ Γ args args' _ _ n m ha hb en) (hPair Γ)) as ea.
  pose proof (cumul_Construct typing Σ Γ Conv i k u v args args'
    mdecl idecl cdecl (typing_wf_local ht) hd cu cv ei ea) as hc.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hc).1 as hCanonical.
  exact (conversion_along_cumul_path Γ Conv
    (tConstruct i k u args) (tConstruct i k v args')
    (cstr_node_type i mdecl cdecl u args) A
    (typing_unique_path wfΣ Γ _ _ _ hCanonical ht) hc).
Qed.

(** The inductive comparison exposes corresponding normalized arguments
    before any dependent type transport is attempted. *)
Lemma deep_type_ind_comparison_data {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ A B i u v n m S S' :
  deep_type Σ Γ A (nfInd i (normal_instance u) n) S ->
  deep_type Σ Γ B (nfInd i (normal_instance v) m) S' ->
  normal_form_eqb Σ (nfInd i (normal_instance u) n)
    (nfInd i (normal_instance v) m) = true ->
  ∑ args args' md id,
    normal_derivation Σ (nj_red_type Γ A (tInd i u args) S) ×
    normal_derivation Σ (nj_red_type Γ B (tInd i v args') S') ×
    declared_inductive Σ i md id ×
    consistent_instance_ext Σ md.(ind_universes) u ×
    consistent_instance_ext Σ md.(ind_universes) v ×
    normal_sort_eqb Σ S id.(ind_sort)@[u] = true ×
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) n ×
    deep_args Σ Γ args' (List.rev (ind_telescope md id v)) m ×
    cmp_universe_instance (compare_universe Σ Conv) u v ×
    All2 (normal_arg_pair Σ Γ) args args'.
Proof.
  intros hA hB e.
  destruct (deep_type_ind_source_consistent wfΣ Γ A i u n S hA)
    as [args [md [id [hrA [hdA [cu [_ [eS ha]]]]]]]].
  destruct (deep_type_ind_source_consistent wfΣ Γ B i v m S' hB)
    as [args' [md' [id' [hrB [hdB [cv [_ [_ hb]]]]]]]].
  pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_inductive_to_gen in hdAg, hdBg; tea.
  destruct (declared_inductive_inj hdAg hdBg) as [hmd hid].
  subst md' id'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 en].
  apply andb_true_iff in e0 as [_ ei].
  apply normal_instance_eqb_spec in ei.
  exists args, args', md, id.
  split; [exact hrA|]. split; [exact hrB|].
  split; [exact hdA|]. split; [exact cu|]. split; [exact cv|].
  split; [exact eS|].
  split; [exact ha|]. split; [exact hb|].
  split; [exact ei|exact (deep_args_pairwise Σ Γ _ _ _ _ _ _ ha hb en)].
Qed.

Theorem deep_type_ind_comparison_sound_of_args {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ A B i u v n m S S' :
  deep_type Σ Γ A (nfInd i (normal_instance u) n) S ->
  deep_type Σ Γ B (nfInd i (normal_instance v) m) S' ->
  normal_form_eqb Σ (nfInd i (normal_instance u) n)
    (nfInd i (normal_instance v) m) = true ->
  (forall args args' md id,
    declared_inductive Σ i md id ->
    deep_args Σ Γ args (List.rev (ind_telescope md id u)) n ->
    deep_args Σ Γ args' (List.rev (ind_telescope md id v)) m ->
    All2 (normal_arg_pair Σ Γ) args args' ->
    cumul_ctx_inst (fun Γ t u T => cumulSpec0 typing Σ Γ Conv t u T)
      Γ args args' (List.rev (ind_telescope md id u))) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e hArgs.
  destruct (deep_type_ind_comparison_data wfΣ Γ A B i u v n m S S' hA hB e)
    as [args [args' [md [id [hrA [hrB [hd [cu [cv [eS [ha [hb [ei hp]]]]]]]]]]]]].
  eapply (normal_ind_reduction_comparison_from_args wfΣ hd cu cv eS hrA hrB).
  - apply normal_instance_eqb_spec. exact ei.
  - exact (hArgs args args' md id hd ha hb hp).
Qed.

Theorem deep_type_ind_comparison_sound_of_pairs {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    (hPair : NormalArgPairSound Σ) Γ A B i u v n m S S' :
  deep_type Σ Γ A (nfInd i (normal_instance u) n) S ->
  deep_type Σ Γ B (nfInd i (normal_instance v) m) S' ->
  normal_form_eqb Σ (nfInd i (normal_instance u) n)
    (nfInd i (normal_instance v) m) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e.
  eapply (deep_type_ind_comparison_sound_of_args wfΣ Γ A B i u v n m S S'
    hA hB e).
  intros args args' md id hd ha hb hp.
  exact (cumul_ctx_inst_of_normal_arg_pairs Γ args args'
    (List.rev (ind_telescope md id u))
    (normal_derivation_typing Σ _ ha) hp (hPair Γ)).
Qed.

Theorem deep_type_ind_nil_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ A B i u v S S' :
  deep_type Σ Γ A (nfInd i (normal_instance u) nfNil) S ->
  deep_type Σ Γ B (nfInd i (normal_instance v) nfNil) S' ->
  normal_form_eqb Σ (nfInd i (normal_instance u) nfNil)
    (nfInd i (normal_instance v) nfNil) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hA hB e.
  eapply (deep_type_ind_comparison_sound_of_args wfΣ Γ A B i u v
    nfNil nfNil S S' hA hB e).
  intros args args' md id hd ha hb hp.
  pose proof (deep_args_nil_args Σ Γ args _ ha) as ->.
  pose proof (deep_args_nil_args Σ Γ args' _ hb) as ->.
  exact (cumul_ctx_inst_empty Γ _ (normal_derivation_typing Σ _ ha)).
Qed.

Theorem deep_normal_proof_retype_ind_nil {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t w A B i u v nA mA sa sb T :
  deep_normal Σ Γ t (nfProof (nfInd i (normal_instance u) nfNil)) A nA sa ->
  deep_normal Σ Γ w (nfProof (nfInd i (normal_instance v) nfNil)) B mA sb ->
  normal_form_eqb Σ (nfInd i (normal_instance u) nfNil)
    (nfInd i (normal_instance v) nfNil) = true ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t w T.
Proof.
  intros ht hw e hT.
  pose proof (normal_derivation_proof_type Σ _ ht _ eq_refl) as hA.
  pose proof (normal_derivation_proof_type Σ _ hw _ eq_refl) as hB.
  pose proof (deep_type_ind_nil_comparison_sound wfΣ Γ A B i u v
    sProp sProp hA hB e) as cAB.
  exact (deep_normal_proof_retype_of_type_conv wfΣ Γ t w A B
    (nfInd i (normal_instance u) nfNil)
    (nfInd i (normal_instance v) nfNil)
    nA mA sa sb T ht hw cAB hT).
Qed.

Lemma deep_type_rel_context_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B i j S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfRel i) S ->
  deep_type Σ Δ B (nfRel j) S' ->
  normal_form_eqb Σ (nfRel i) (nfRel j) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e. cbn [normal_form_eqb] in e.
  apply Nat.eqb_eq in e. subst j.
  destruct (deep_type_atom_sound wfΣ Γ A _ S (tRel i) hA eq_refl)
    as [ha ca].
  destruct (deep_type_atom_sound wfΣ Δ B _ S' (tRel i) hB eq_refl)
    as [_ cb].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cb) as cbΓ.
  assert (cBsym : cumulSpec0 typing Σ Γ Conv (tRel i) B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ ha cBsym) as cbr.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|exact cbr].
Qed.

Lemma deep_type_sort_context_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B a b S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfSort a) S ->
  deep_type Σ Δ B (nfSort b) S' ->
  normal_form_eqb Σ (nfSort a) (nfSort b) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB eAB.
  pose proof (normal_derivation_sort_index Σ _ hA) as eA.
  pose proof (normal_derivation_sort_index Σ _ hB) as eB.
  cbn [normal_sort_index_property] in eA, eB.
  assert (eSuper : normal_sort_eqb Σ (Sort.super a) (Sort.super b) = true).
  { apply normal_sort_eqb_spec, compare_sort_super'.
    cbn [normal_form_eqb] in eAB.
    now apply normal_sort_eqb_spec. }
  assert (eSS' : normal_sort_eqb Σ S S' = true).
  { eapply normal_sort_eqb_trans; [exact eA|].
    eapply normal_sort_eqb_trans; [exact eSuper|].
    now apply normal_sort_eqb_sym. }
  destruct (deep_type_atom_sound wfΣ Γ A _ S (tSort a) hA eq_refl)
    as [ha ca].
  destruct (deep_type_atom_sound wfΣ Δ B _ S' (tSort b) hB eq_refl)
    as [hb cb].
  pose proof (normal_ctx_bridge_typing wfΣ hm hb) as hbΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cb) as cbΓ.
  pose proof (typing_wf_sort wfΣ ha) as wS.
  pose proof (typing_wf_sort wfΣ hbΓ) as wS'.
  pose proof (typing_retype_sort_eqb wfΣ wS eSS' hbΓ) as hb'.
  pose proof (normal_atoms_eqb_sound wfΣ Γ (nfSort a) (nfSort b)
    (tSort a) (tSort b) (tSort S) ha hb' eq_refl eq_refl eAB) as cab.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact cab|].
  apply cumul_Sym.
  exact (conv_retype_sort_eqb (typing_wf_local hbΓ) wS wS'
    eSS' cbΓ).
Qed.

Lemma deep_type_const_context_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B c u v S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfConst c (normal_instance u)) S ->
  deep_type Σ Δ B (nfConst c (normal_instance v)) S' ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ eInst].
  apply normal_instance_eqb_spec in eInst.
  destruct (normal_derivation_const_origin Σ _ hA u
    (read_normal_instance_encode u)) as [declA [dA hCanonA]].
  destruct (normal_derivation_const_origin Σ _ hB v
    (read_normal_instance_encode v)) as [declB [dB hCanonB]].
  pose proof dA as dAg. pose proof dB as dBg.
  unshelve eapply declared_constant_to_gen in dAg, dBg; tea.
  pose proof (declared_constant_inj declA declB dAg dBg) as heq.
  subst declB.
  pose proof (ept_Const_consistent hCanonA) as [declA' [dA' cu]].
  pose proof (ept_Const_consistent hCanonB) as [declB' [dB' cv]].
  assert (ea : declA' = declA).
  { unshelve eapply declared_constant_to_gen in dA'; tea.
    unshelve eapply declared_constant_to_gen in dA; tea.
    eapply declared_constant_inj; eassumption. }
  assert (eb : declB' = declA).
  { unshelve eapply declared_constant_to_gen in dB'; tea.
    unshelve eapply declared_constant_to_gen in dB; tea.
    eapply declared_constant_inj; eassumption. }
  subst declA' declB'.
  assert (eAtomA : normal_atom (nfConst c (normal_instance u)) =
    Some (tConst c u)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (eAtomB : normal_atom (nfConst c (normal_instance v)) =
    Some (tConst c v)) by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (deep_type_atom_sound wfΣ Γ A _ S (tConst c u) hA eAtomA)
    as [ha ca].
  destruct (deep_type_atom_sound wfΣ Δ B _ S' (tConst c v) hB eAtomB)
    as [_ cb].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cb) as cbΓ.
  assert (hConst : cumulSpec0 typing Σ Γ Conv (tConst c u) (tConst c v)
    declA.(cst_type)@[u]).
  { eapply cumul_Const; [exact (typing_wf_local ha)|exact dA|
      exact cu|exact cv|exact eInst]. }
  pose proof (conversion_along_cumul_path Γ Conv (tConst c u) (tConst c v)
    _ (tSort S) (typing_unique_path wfΣ Γ (tConst c u) _ _ hCanonA ha)
    hConst) as hConstS.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hConstS).2 as hvS.
  assert (cBsym : cumulSpec0 typing Σ Γ Conv (tConst c v) B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hvS cBsym) as cbr.
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact ca|].
  eapply cumul_Trans; [exact (typing_closed_context ha)|exact hConstS|exact cbr].
Qed.

Theorem deep_type_atomic_context_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B n m S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n S ->
  deep_type Σ Δ B m S' ->
  normal_form_eqb Σ n m = true ->
  (∑ atom, normal_atom n = Some atom) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e [atom ha].
  destruct (normal_atom_eqb_shape Σ n m atom ha e) as [atom' hb].
  destruct n, m; cbn [normal_atom] in ha, hb; try discriminate;
    cbn [normal_form_eqb] in e; try discriminate.
  - eapply (deep_type_rel_context_comparison_sound wfΣ); eassumption.
  - eapply (deep_type_sort_context_comparison_sound wfΣ); eassumption.
  - destruct (read_normal_instance n) as [u|] eqn:eu;
      cbn in ha; try discriminate.
    destruct (read_normal_instance m) as [v|] eqn:ev;
      cbn in hb; try discriminate.
    apply read_normal_instance_decode in eu, ev. subst n m.
    apply andb_true_iff in e as [ec ei].
    apply eqb_eq in ec. subst name0.
    eapply (deep_type_const_context_comparison_sound wfΣ);
      [exact hm|exact hA|exact hB|].
    cbn [normal_form_eqb]. now rw eqb_refl.
Qed.

Theorem deep_type_product_whnf_atomic_components_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B r r' sa sb sa' sb' nDom nCod mDom mCod S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type_whnf Σ Γ A (nfProd r sa sb nDom nCod) S ->
  deep_type_whnf Σ Δ B (nfProd r' sa' sb' mDom mCod) S' ->
  normal_form_eqb Σ (nfProd r sa sb nDom nCod)
    (nfProd r' sa' sb' mDom mCod) = true ->
  (∑ atom, normal_atom nDom = Some atom) ->
  (∑ atom, normal_atom nCod = Some atom) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e hatDom hatCod.
  destruct (deep_type_whnf_product_inv Γ A r sa sb nDom nCod S hA)
    as [na [Dom [Cod [-> [er [hProd [eS [hDom hCod]]]]]]]].
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Γ ,, vass na sa Dom) Cod nCod sb hCod)) as hwCod.
  pose proof (All_local_env_tip hwCod).2 as hj.
  eapply (deep_type_product_whnf_comparison_step wfΣ hm hj hProd
    hDom hCod eS hB).
  - now rw er.
  - intros Δ0 X n s hm0 hX ex.
    exact (deep_type_atomic_context_comparison_sound wfΣ Γ Δ0 Dom X
      nDom n sa s hm0 hDom hX ex hatDom).
  - intros Δ0 X n s hm0 hX ex.
    exact (deep_type_atomic_context_comparison_sound wfΣ
      (Γ ,, vass na sa Dom) Δ0 Cod X nCod n sb s
      hm0 hCod hX ex hatCod).
Qed.

Theorem deep_type_product_atomic_components_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B r r' sa sb sa' sb' nDom nCod mDom mCod S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfProd r sa sb nDom nCod) S ->
  deep_type Σ Δ B (nfProd r' sa' sb' mDom mCod) S' ->
  normal_form_eqb Σ (nfProd r sa sb nDom nCod)
    (nfProd r' sa' sb' mDom mCod) = true ->
  (∑ atom, normal_atom nDom = Some atom) ->
  (∑ atom, normal_atom nCod = Some atom) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e hatDom hatCod.
  destruct (deep_type_reduction_certificate Σ Γ A _ S hA)
    as [A' [hr hAwh]].
  eapply (deep_type_reduction_comparison_step wfΣ hm hr hAwh hB e).
  intros Δ0 X p R hm0 hX ep.
  destruct p; cbn [normal_form_eqb] in ep; try discriminate.
  eapply (deep_type_product_whnf_atomic_components_sound wfΣ);
    [exact hm0|exact hAwh|exact hX|exact ep|exact hatDom|exact hatCod].
Qed.

Theorem deep_normal_proof_retype_product_atomic_components
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B r r' sa sb sa' sb' nDom nCod mDom mCod nA mA s s' T :
  deep_normal Σ Γ t
    (nfProof (nfProd r sa sb nDom nCod)) A nA s ->
  deep_normal Σ Γ u
    (nfProof (nfProd r' sa' sb' mDom mCod)) B mA s' ->
  normal_form_eqb Σ (nfProd r sa sb nDom nCod)
    (nfProd r' sa' sb' mDom mCod) = true ->
  (∑ atom, normal_atom nDom = Some atom) ->
  (∑ atom, normal_atom nCod = Some atom) ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu e hatDom hatCod hT.
  pose proof (normal_derivation_proof_type Σ _ ht _ eq_refl) as hA.
  pose proof (normal_derivation_proof_type Σ _ hu _ eq_refl) as hB.
  pose proof (typing_wf_local (deep_type_has_type Σ Γ A _ sProp hA)) as hw.
  pose proof (deep_type_product_atomic_components_sound wfΣ Γ Γ A B
    r r' sa sb sa' sb' nDom nCod mDom mCod sProp sProp
    (normal_ctx_bridge_refl hw) hA hB e hatDom hatCod) as cAB.
  exact (deep_normal_proof_retype_of_type_conv wfΣ Γ t u A B
    (nfProd r sa sb nDom nCod)
    (nfProd r' sa' sb' mDom mCod)
    nA mA s s' T ht hu cAB hT).
Qed.

Lemma normal_ind_context_reduction_comparison_from_args
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ A B i u v S S' md id args args'} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_inductive Σ i md id ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  normal_derivation Σ (nj_red_type Γ A (tInd i u args) S) ->
  normal_derivation Σ (nj_red_type Δ B (tInd i v args') S') ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  cumul_ctx_inst (fun Γ t u T => cumulSpec0 typing Σ Γ Conv t u T)
    Γ args args' (List.rev (ind_telescope md id u)) ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hd cu cv eS hRedA hRedB ei ea.
  apply normal_instance_eqb_spec in ei.
  pose proof (normal_derivation_atom_sound wfΣ _ hRedA) as [hAT cAA'].
  pose proof (normal_derivation_atom_sound wfΣ _ hRedB) as [_ cBB'].
  pose proof (normal_ctx_bridge_cumul wfΣ hm cBB') as cBB'Γ.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cAA').2 as hA'T.
  pose proof (normal_ind_comparison_from_args wfΣ
    (typing_wf_local hAT) hd cu cv hA'T eS ei ea) as cA'B'.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cA'B').2 as hB'T.
  assert (cB'B : cumulSpec0 typing Σ Γ Conv (tInd i v args') B (tSort S'))
    by now apply cumul_Sym.
  pose proof (normal_conversion_retype_sort wfΣ hB'T cB'B) as cB'Br.
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cAA'|].
  eapply cumul_Trans; [exact (typing_closed_context hAT)|exact cA'B'|exact cB'Br].
Qed.

Theorem deep_type_ind_args_context_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B i u v n m S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfInd i (normal_instance u) n) S ->
  deep_type Σ Δ B (nfInd i (normal_instance v) m) S' ->
  normal_form_eqb Σ (nfInd i (normal_instance u) n)
    (nfInd i (normal_instance v) m) = true ->
  args_comparison_sound Σ n ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e hat.
  destruct (deep_type_ind_source_consistent wfΣ Γ A i u n S hA)
    as [args [md [id [hrA [hdA [cu [_ [eS ha]]]]]]]].
  destruct (deep_type_ind_source_consistent wfΣ Δ B i v m S' hB)
    as [args' [md' [id' [hrB [hdB [cv [_ [_ hb]]]]]]]].
  pose proof hdA as hdAg. pose proof hdB as hdBg.
  unshelve eapply declared_inductive_to_gen in hdAg, hdBg; tea.
  destruct (declared_inductive_inj hdAg hdBg) as [hmd hid].
  subst md' id'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [_ eInst].
  pose proof (deep_args_sound_pairwise Σ Γ Δ args args'
    _ _ n m ha hb eArgs hat) as hp.
  pose proof (cumul_ctx_inst_of_sound_arg_pairs Γ Δ
    args args' (List.rev (ind_telescope md id u)) hm
    (normal_derivation_typing Σ _ ha) hp) as ea.
  exact (normal_ind_context_reduction_comparison_from_args wfΣ
    hm hdA cu cv eS hrA hrB eInst ea).
Qed.

Definition normal_type_head_fragment {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  (∑ atom, normal_atom n = Some atom) +
  (∑ i u args,
    n = nfInd i (normal_instance u) args × args_comparison_sound Σ args).

Theorem deep_type_head_fragment_context_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B n m S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n S ->
  deep_type Σ Δ B m S' ->
  normal_form_eqb Σ n m = true ->
  normal_type_head_fragment Σ n ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e [hat|[i [u [args [-> hat]]]]].
  - exact (deep_type_atomic_context_comparison_sound wfΣ
      Γ Δ A B n m S S' hm hA hB e hat).
  - destruct m; cbn [normal_form_eqb] in e; try discriminate.
    pose proof e as eCopy.
    apply andb_true_iff in eCopy as [e0 eArgs].
    apply andb_true_iff in e0 as [ei eInst].
    apply eqb_eq in ei. subst.
    destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
    eapply (deep_type_ind_args_context_sound wfΣ);
      [exact hm|exact hA|exact hB|exact e|exact hat].
Qed.

Theorem deep_type_product_whnf_head_components_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B r r' sa sb sa' sb' nDom nCod mDom mCod S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type_whnf Σ Γ A (nfProd r sa sb nDom nCod) S ->
  deep_type_whnf Σ Δ B (nfProd r' sa' sb' mDom mCod) S' ->
  normal_form_eqb Σ (nfProd r sa sb nDom nCod)
    (nfProd r' sa' sb' mDom mCod) = true ->
  normal_type_head_fragment Σ nDom ->
  normal_type_head_fragment Σ nCod ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e hDomFrag hCodFrag.
  destruct (deep_type_whnf_product_inv Γ A r sa sb nDom nCod S hA)
    as [na [Dom [Cod [-> [er [hProd [eS [hDom hCod]]]]]]]].
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Γ ,, vass na sa Dom) Cod nCod sb hCod)) as hwCod.
  pose proof (All_local_env_tip hwCod).2 as hj.
  eapply (deep_type_product_whnf_comparison_step wfΣ hm hj hProd
    hDom hCod eS hB).
  - now rw er.
  - intros Δ0 X n s hm0 hX ex.
    exact (deep_type_head_fragment_context_sound wfΣ Γ Δ0 Dom X
      nDom n sa s hm0 hDom hX ex hDomFrag).
  - intros Δ0 X n s hm0 hX ex.
    exact (deep_type_head_fragment_context_sound wfΣ
      (Γ ,, vass na sa Dom) Δ0 Cod X nCod n sb s
      hm0 hCod hX ex hCodFrag).
Qed.

Theorem deep_type_product_head_components_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B r r' sa sb sa' sb' nDom nCod mDom mCod S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfProd r sa sb nDom nCod) S ->
  deep_type Σ Δ B (nfProd r' sa' sb' mDom mCod) S' ->
  normal_form_eqb Σ (nfProd r sa sb nDom nCod)
    (nfProd r' sa' sb' mDom mCod) = true ->
  normal_type_head_fragment Σ nDom ->
  normal_type_head_fragment Σ nCod ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e hDomFrag hCodFrag.
  destruct (deep_type_reduction_certificate Σ Γ A _ S hA)
    as [A' [hr hAwh]].
  eapply (deep_type_reduction_comparison_step wfΣ hm hr hAwh hB e).
  intros Δ0 X p R hm0 hX ep.
  destruct p; cbn [normal_form_eqb] in ep; try discriminate.
  eapply (deep_type_product_whnf_head_components_sound wfΣ);
    [exact hm0|exact hAwh|exact hX|exact ep|
      exact hDomFrag|exact hCodFrag].
Qed.

Fixpoint structural_type_form {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfRel _ | nfSort _ => unit
  | nfConst _ inst => ∑ u, inst = normal_instance u
  | nfInd _ inst args =>
      (∑ u, inst = normal_instance u) × args_comparison_sound Σ args
  | nfProd _ _ _ dom cod =>
      structural_type_form Σ dom × structural_type_form Σ cod
  | _ => Empty_set
  end.

Theorem deep_type_structural_context_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B n m S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n S ->
  deep_type Σ Δ B m S' ->
  normal_form_eqb Σ n m = true ->
  structural_type_form Σ n ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  revert Γ Δ A B m S S'.
  induction n; intros Γ0 Δ0 A0 B0 m0 S0 S0' hm hA hB e hFrag;
    cbn [structural_type_form] in hFrag;
    try solve [destruct hFrag].
  - eapply (deep_type_atomic_context_comparison_sound wfΣ);
      [exact hm|exact hA|exact hB|exact e|].
    exists (tRel index). reflexivity.
  - eapply (deep_type_atomic_context_comparison_sound wfΣ);
      [exact hm|exact hA|exact hB|exact e|].
    exists (tSort s). reflexivity.
  - destruct hFrag as [hDom hCod].
    destruct m0; cbn [normal_form_eqb] in e; try discriminate.
    destruct (deep_type_reduction_certificate Σ Γ0 A0 _ S0 hA)
      as [A' [hr hAwh]].
    eapply (deep_type_reduction_comparison_step wfΣ hm hr hAwh hB e).
    intros Δ1 X p R hm1 hX ep.
    destruct p; cbn [normal_form_eqb] in ep; try discriminate.
    destruct (deep_type_whnf_product_inv Γ0 A' r domain_sort codomain_sort
      n1 n2 S0 hAwh)
      as [na [Dom [Cod [-> [er [hProd [eS [hDom' hCod']]]]]]]].
    pose proof (typing_wf_local (deep_type_has_type Σ
      (Γ0 ,, vass na domain_sort Dom) Cod n2 codomain_sort hCod')) as hwCod.
    pose proof (All_local_env_tip hwCod).2 as hj.
    eapply (deep_type_product_whnf_comparison_step wfΣ hm1 hj hProd
      hDom' hCod' eS hX).
    + now rw er.
    + intros Δ2 Y q U hm2 hY eqY.
      exact (IHn1 Γ0 Δ2 Dom Y q domain_sort U hm2 hDom' hY eqY hDom).
    + intros Δ2 Y q U hm2 hY eqY.
      exact (IHn2 (Γ0 ,, vass na domain_sort Dom) Δ2 Cod Y q codomain_sort U
        hm2 hCod' hY eqY hCod).
  - destruct hFrag as [u ->].
    eapply (deep_type_atomic_context_comparison_sound wfΣ);
      [exact hm|exact hA|exact hB|exact e|].
    exists (tConst name u). cbn [normal_atom].
    now rw read_normal_instance_encode.
  - destruct hFrag as [[u ->] hat].
    destruct m0; cbn [normal_form_eqb] in e; try discriminate.
    pose proof e as eCopy.
    apply andb_true_iff in eCopy as [e0 eArgs].
    apply andb_true_iff in e0 as [ei eInst].
    apply eqb_eq in ei. subst.
    destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
    eapply (deep_type_ind_args_context_sound wfΣ);
      [exact hm|exact hA|exact hB|exact e|exact hat].
Qed.

(** The syntactic way into the type comparison, for the forms whose shape
    already determines it. *)
Lemma structural_type_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  structural_type_form Σ n -> DeepTypeContextComparisonAt Σ n.
Proof.
  intros hFrag Γ Δ A B m S S' hm hA hB e.
  exact (deep_type_structural_context_sound wfΣ Γ Δ A B n m S S'
    hm hA hB e hFrag).
Qed.

Theorem deep_normal_proof_retype_structural_type {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B p q nA mA sa sb T :
  deep_normal Σ Γ t (nfProof p) A nA sa ->
  deep_normal Σ Γ u (nfProof q) B mA sb ->
  normal_form_eqb Σ p q = true ->
  structural_type_form Σ p ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu e hp hT.
  pose proof (normal_derivation_proof_type Σ _ ht _ eq_refl) as hA.
  pose proof (normal_derivation_proof_type Σ _ hu _ eq_refl) as hB.
  pose proof (typing_wf_local (deep_type_has_type Σ Γ A p sProp hA)) as hw.
  pose proof (deep_type_structural_context_sound wfΣ Γ Γ A B p q
    sProp sProp (normal_ctx_bridge_refl hw) hA hB e hp) as cAB.
  exact (deep_normal_proof_retype_of_type_conv wfΣ Γ t u A B p q
    nA mA sa sb T ht hu cAB hT).
Qed.

Theorem deep_normal_structural_fragment_retype {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A B n m nA mA sa sb T :
  deep_normal Σ Γ t n A nA sa ->
  deep_normal Σ Γ u m B mA sb ->
  normal_form_eqb Σ n m = true ->
  ((∑ atom, normal_atom n = Some atom) +
    (∑ p, n = nfProof p × structural_type_form Σ p)) ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros ht hu e [hat|[p [-> hp]]] hT.
  - exact (deep_normal_atomic_retype wfΣ Γ t u A B n m nA mA
      sa sb T ht hu e hat hT).
  - destruct m; cbn [normal_form_eqb] in e; try discriminate.
    exact (deep_normal_proof_retype_structural_type wfΣ Γ t u A B p m
      nA mA sa sb T ht hu e hp hT).
Qed.

Lemma deep_normal_whnf_product_as_type {cf : checker_flags}
    (Σ : global_env_ext) Γ na sa sb Dom Cod S U nDom nCod :
  deep_normal_whnf Σ Γ (tProd na sa sb Dom Cod)
    (nfProd na.(binder_relevance) sa sb nDom nCod)
    (tSort S) (nfSort S) U ->
  deep_type_whnf Σ Γ (tProd na sa sb Dom Cod)
    (nfProd na.(binder_relevance) sa sb nDom nCod) S.
Proof.
  intro h. dependent destruction h; try discriminate.
  - inversion H; subst. eapply dn_type_prod; eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Theorem deep_type_product_whnf_structural_components_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ A B r r' sa sb sa' sb' nDom nCod mDom mCod S S' :
  normal_ctx_bridge Σ Γ Δ ->
  deep_type_whnf Σ Γ A (nfProd r sa sb nDom nCod) S ->
  deep_type_whnf Σ Δ B (nfProd r' sa' sb' mDom mCod) S' ->
  normal_form_eqb Σ (nfProd r sa sb nDom nCod)
    (nfProd r' sa' sb' mDom mCod) = true ->
  structural_type_form Σ nDom ->
  structural_type_form Σ nCod ->
  cumulSpec0 typing Σ Γ Conv A B (tSort S).
Proof.
  intros hm hA hB e hDomFrag hCodFrag.
  destruct (deep_type_whnf_product_inv Γ A r sa sb nDom nCod S hA)
    as [na [Dom [Cod [-> [er [hProd [eS [hDom hCod]]]]]]]].
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Γ ,, vass na sa Dom) Cod nCod sb hCod)) as hwCod.
  pose proof (All_local_env_tip hwCod).2 as hj.
  eapply (deep_type_product_whnf_comparison_step wfΣ hm hj hProd
    hDom hCod eS hB).
  - now rw er.
  - intros Δ0 X n s hm0 hX ex.
    exact (deep_type_structural_context_sound wfΣ Γ Δ0 Dom X
      nDom n sa s hm0 hDom hX ex hDomFrag).
  - intros Δ0 X n s hm0 hX ex.
    exact (deep_type_structural_context_sound wfΣ
      (Γ ,, vass na sa Dom) Δ0 Cod X nCod n sb s
      hm0 hCod hX ex hCodFrag).
Qed.

Lemma deep_normal_whnf_ind_as_type {cf : checker_flags}
    (Σ : global_env_ext) Γ i u args S U nargs :
  deep_normal_whnf Σ Γ (tInd i u args)
    (nfInd i (normal_instance u) nargs)
    (tSort S) (nfSort S) U ->
  deep_type_whnf Σ Γ (tInd i u args)
    (nfInd i (normal_instance u) nargs) S.
Proof.
  intro h. dependent destruction h.
  - inversion H; subst. eapply dn_type_ind; eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_type_whnf_to_type {cf : checker_flags}
    (Σ : global_env_ext) Γ T n S :
  whnf Σ Γ T -> deep_type_whnf Σ Γ T n S ->
  deep_type Σ Γ T n S.
Proof.
  intros hw hn.
  eapply dn_type_red; [|exact hn].
  eapply dn_red_type.
  - exact (normal_derivation_type_sorting Σ _ hn).
  - apply dn_red_refl.
  - exact hw.
  - exact (cumul_Refl typing Σ Γ Conv T (tSort S)
      (normal_derivation_type_sorting Σ _ hn)).
Qed.

Lemma deep_normal_whnf_product_shape {cf : checker_flags}
    (Σ : global_env_ext) Γ t A nA s r sa sb nDom nCod :
  deep_normal_whnf Σ Γ t (nfProd r sa sb nDom nCod) A nA s ->
  ∑ na Dom Cod S,
    t = tProd na sa sb Dom Cod ×
    A = tSort S × nA = nfSort S ×
    na.(binder_relevance) = r.
Proof.
  intro h. dependent destruction h; try discriminate.
  - injection H as hr hsa hsb hnDom hnCod.
    subst sa sb nDom nCod.
    exists na, A0, B, S. repeat split; try reflexivity.
    now symmetry.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_product_reduction_certificate {cf : checker_flags}
    (Σ : global_env_ext) Γ t A nA s r sa sb nDom nCod :
  deep_normal Σ Γ t (nfProd r sa sb nDom nCod) A nA s ->
  ∑ t' na Dom Cod S,
    normal_derivation Σ (nj_red_type Γ A (tSort S) s) ×
    normal_derivation Σ (nj_red_term Γ t t' (tSort S) s) ×
    t' = tProd na sa sb Dom Cod ×
    na.(binder_relevance) = r ×
    deep_normal_whnf Σ Γ t'
      (nfProd r sa sb nDom nCod) (tSort S) (nfSort S) s.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate.
  destruct (deep_normal_whnf_product_shape Σ Γ t' A' nA s
    r sa sb nDom nCod h3)
    as [na [Dom [Cod [S [et [eA [en er]]]]]]].
  subst t' A' nA.
  exists (tProd na sa sb Dom Cod), na, Dom, Cod, S.
  repeat split; try assumption; reflexivity.
Qed.

Lemma deep_normal_whnf_ind_shape {cf : checker_flags}
    (Σ : global_env_ext) Γ t A nA s i u nargs :
  deep_normal_whnf Σ Γ t (nfInd i (normal_instance u) nargs) A nA s ->
  ∑ args S,
    t = tInd i u args × A = tSort S × nA = nfSort S.
Proof.
  intro h. dependent destruction h; try discriminate.
  - injection H as hi hu hnargs.
    apply normal_instance_injective in hu.
    subst.
    exists args, S. repeat split; reflexivity.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_whnf_construct_positive_shape {cf : checker_flags}
    (Σ : global_env_ext) Γ t A nA s i k u nargs :
  k <> 0 ->
  deep_normal_whnf Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md id cd,
    t = tConstruct i k u args ×
    declared_constructor Σ (i, k) md id cd ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md cd u)) nargs.
Proof.
  intros hk h. dependent destruction h; try discriminate.
  - injection H as hi hki hu hnargs.
    apply normal_instance_injective in hu. subst.
    exists args, mdecl, idecl, cdecl.
    exact (eq_refl, (d, h2)).
  - injection H as hi hki hu hnargs. exfalso. exact (hk hki).
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Definition neutral_certificate_prop {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_normal_whnf Γ t n _ nA _ =>
      neutral_nf n = true ->
      ∑ A' nA' s',
        normal_derivation Σ (nj_neutral Γ t n A' s') ×
        deep_type Σ Γ A' nA' s' ×
        normal_form_eqb Σ nA nA' = true
  | _ => unit
  end.

Lemma normal_derivation_neutral_certificate {cf : checker_flags}
    Σ j (h : normal_derivation Σ j) : neutral_certificate_prop Σ j.
Proof.
  induction h; cbn [neutral_certificate_prop] in *;
    try exact tt;
    try (intro hn; cbn [neutral_nf] in hn; discriminate hn).
  intro hn. exists A', nA', s'. exact (h2, (h3, e0)).
Qed.

Lemma deep_normal_whnf_neutral_certificate {cf : checker_flags}
    (Σ : global_env_ext) Γ t n A nA s :
  neutral_nf n = true ->
  deep_normal_whnf Σ Γ t n A nA s ->
  ∑ A' nA' s',
    normal_derivation Σ (nj_neutral Γ t n A' s') ×
    deep_type Σ Γ A' nA' s' ×
    normal_form_eqb Σ nA nA' = true.
Proof. intros hn h. exact (normal_derivation_neutral_certificate Σ _ h hn). Qed.

Lemma deep_normal_neutral_reduction_certificate {cf : checker_flags}
    (Σ : global_env_ext) Γ t n A nA s :
  neutral_nf n = true ->
  deep_normal Σ Γ t n A nA s ->
  ∑ t' T A' nA' s',
    normal_derivation Σ (nj_red_term Γ t t' T s) ×
    normal_derivation Σ (nj_neutral Γ t' n A' s') ×
    deep_type Σ Γ A' nA' s' ×
    normal_form_eqb Σ nA nA' = true.
Proof.
  intros hn h. unfold deep_normal in h. depelim h; try discriminate.
  destruct (deep_normal_whnf_neutral_certificate Σ Γ t' n A' nA s hn h3)
    as [A'' [nA' [s' [hNeutral [hType eType]]]]].
  exists t', A', A'', nA', s'.
  exact (h2, (hNeutral, (hType, eType))).
Qed.

Lemma deep_normal_neutral_comparison_lift
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t w A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ w m A mA s' ->
  neutral_nf n = true -> neutral_nf m = true ->
  normal_form_eqb Σ n m = true ->
  (forall t' w' TL AL AR nAL nAR sAL sAR,
    normal_derivation Σ (nj_neutral Γ t' n AL sAL) ->
    normal_derivation Σ (nj_neutral Γ w' m AR sAR) ->
    deep_type Σ Γ AL nAL sAL ->
    deep_type Σ Γ AR nAR sAR ->
    typing Σ Γ t' TL ->
    normal_form_eqb Σ n m = true ->
    cumulSpec0 typing Σ Γ Conv t' w' TL) ->
  cumulSpec0 typing Σ Γ Conv t w A.
Proof.
  intros ht hw hn hm e hNeutral.
  destruct (deep_normal_neutral_reduction_certificate Σ Γ t n A nA s hn ht)
    as [t' [TL [AL [nAL [sAL [hrT [hL [hAL eAL]]]]]]]].
  destruct (deep_normal_neutral_reduction_certificate Σ Γ w m A mA s' hm hw)
    as [w' [TR [AR [nAR [sAR [hrW [hR [hAR eAR]]]]]]]].
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htT cT].
  destruct (normal_derivation_atom_sound wfΣ _ hrW) as [hwT cW].
  pose proof (hNeutral t' w' TL AL AR nAL nAR sAL sAR
    hL hR hAL hAR (cumul_typing wfΣ _ _ _ _ _ cT).2 e) as cMid.
  pose proof (normal_derivation_typing Σ _ ht) as htA.
  pose proof (normal_derivation_typing Σ _ hw) as hwA.
  pose proof (conversion_along_cumul_path Γ Conv t w' TL A
    (typing_unique_path wfΣ Γ t _ _ htT htA)
    (cumul_Trans typing Σ Γ Conv t t' w' TL
      (typing_closed_context htT) cT cMid)) as cToRight.
  pose proof (conversion_along_cumul_path Γ Conv w w' TR A
    (typing_unique_path wfΣ Γ w _ _ hwT hwA) cW) as cWRight.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cToRight|].
  now apply cumul_Sym.
Qed.

Lemma normal_derivation_neutral_app_inv {cf : checker_flags}
    {Σ : global_env_ext} {Γ t r sa sb nf nA nB narg T s} :
  normal_derivation Σ (nj_neutral Γ t (nfApp r sa sb nf nA nB narg) T s) ->
  ∑ na A B f a S,
    t = tApp na sa sb A B f a ×
    na.(binder_relevance) = r ×
    lift_typing typing Σ Γ (j_vass_s na A sa) ×
    normal_derivation Σ (nj_neutral Γ f nf (tProd na sa sb A B) S) ×
    deep_type Σ Γ A nA sa ×
    deep_type Σ (Γ ,, vass na sa A) B nB sb ×
    deep_normal Σ Γ a narg A nA sa.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H as er esa esb enf enA enB enarg. subst.
  exists na, A, B, f, a, S.
  refine (eq_refl, (eq_refl, (l, (h2, (h3, (h4, h5)))))).
Qed.

Lemma normal_app_annotation_alpha {cf : checker_flags}
    {Σ : global_env_ext} Γ na na' sa sa' sb sb' A B f a T :
  typing Σ Γ (tApp na sa sb A B f a) T ->
  typing Σ Γ (tApp na' sa' sb' A B f a) T ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A B f a) T.
Proof.
  intros ht hu en ea eb.
  eapply cumul_Alpha; [exact ht|exact hu|].
  eapply eq_App; try reflexivity; [exact en| |].
  - now apply normal_sort_eqb_spec.
  - now apply normal_sort_eqb_spec.
Qed.

Lemma normal_app_comparison_step {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sa' sb sb' A A' B B' f g a b T :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ->
  cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ->
  cumulSpec0 typing Σ Γ Conv a b A ->
  typing Σ Γ (tApp na sa sb A B f a) T ->
  typing Σ Γ (tApp na' sa' sb' A' B' g b) T ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) T.
Proof.
  intros hj cA cB cF cArg ht hu en ea eb.
  pose proof (cumul_App typing Σ Γ Conv na f g a b A A' B B' sa sb
    hj cA cB cF cArg) as hStep.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hStep).1 as hCanonical.
  pose proof (conversion_along_cumul_path Γ Conv
    (tApp na sa sb A B f a) (tApp na sa sb A' B' g b)
    (B{0 := a}) T
    (typing_unique_path wfΣ Γ _ _ _ hCanonical ht) hStep) as hStepT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hStepT).2 as hMid.
  pose proof (normal_app_annotation_alpha Γ na na' sa sa' sb sb'
    A' B' g b T hMid hu en ea eb) as hAlpha.
  eapply cumul_Trans; [exact (typing_closed_context ht)|exact hStepT|exact hAlpha].
Qed.

Lemma normal_app_comparison_step_of_result_conv {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sa' sb sb' A A' B B' f g a b T :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  typing Σ (Γ ,, vass na sa A) B (tSort sb) ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort sa) ->
  cumulSpec0 typing Σ (Γ ,, vass na sa A) Conv B B' (tSort sb) ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb A B) ->
  cumulSpec0 typing Σ Γ Conv a b A ->
  typing Σ Γ (tApp na sa sb A B f a) T ->
  typing Σ Γ (tApp na' sa' sb' A' B' g b) (B'{0 := b}) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A' B' g b) T.
Proof.
  intros hj hB cA cB cF cArg ht hu en ea eb.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cArg) as [ha hb].
  pose proof (ept_subst0_cong hB cB ha hb cArg) as cRes.
  pose proof (cumul_App typing Σ Γ Conv na f g a b A A' B B' sa sb
    hj cA cB cF cArg) as hStep.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hStep).1 as hCanonical.
  pose proof (typing_unique_path wfΣ Γ (tApp na sa sb A B f a)
    (B{0 := a}) T hCanonical ht) as hPath.
  pose proof (conversion_along_cumul_path Γ Conv
    (tApp na sa sb A B f a) (tApp na sa sb A' B' g b)
    (B{0 := a}) T hPath hStep) as hStepT.
  pose proof (cumul_typing wfΣ _ _ _ _ _ hStepT).2 as hMid.
  assert (huLeft : typing Σ Γ (tApp na' sa' sb' A' B' g b) (B{0 := a})).
  { eapply type_Cumul; [exact hu|exact (cumul_typing wfΣ _ _ _ _ _ cRes).1|].
    now apply cumul_Sym. }
  pose proof (typing_along_cumul_path Γ
    (tApp na' sa' sb' A' B' g b) (B{0 := a}) T hPath huLeft) as huT.
  pose proof (normal_app_annotation_alpha Γ na na' sa sa' sb sb'
    A' B' g b T hMid huT en ea eb) as hAlpha.
  eapply cumul_Trans; [exact (typing_closed_context ht)|exact hStepT|exact hAlpha].
Qed.

Theorem normal_app_atomic_components_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sa' sb sb' A B f g a b
      nf mf narg marg nA nB S S' T :
  lift_typing typing Σ Γ (j_vass_s na A sa) ->
  normal_derivation Σ (nj_neutral Γ f nf (tProd na sa sb A B) S) ->
  normal_derivation Σ (nj_neutral Γ g mf (tProd na sa sb A B) S') ->
  deep_type Σ Γ A nA sa ->
  deep_type Σ (Γ ,, vass na sa A) B nB sb ->
  deep_normal Σ Γ a narg A nA sa ->
  deep_normal Σ Γ b marg A nA sa ->
  normal_form_eqb Σ nf mf = true ->
  normal_form_eqb Σ narg marg = true ->
  (∑ x, normal_atom nf = Some x) ->
  (∑ x, normal_atom narg = Some x) ->
  typing Σ Γ (tApp na sa sb A B f a) T ->
  typing Σ Γ (tApp na' sa' sb' A B g b) T ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tApp na sa sb A B f a) (tApp na' sa' sb' A B g b) T.
Proof.
  intros hj hf hg hA hB ha hb ef ea [x hx] hat ht hu en esa esb.
  destruct (normal_atom_eqb_shape Σ nf mf x hx ef) as [y hy].
  destruct (normal_derivation_atom_sound wfΣ _ hf x hx) as [tx cfx].
  destruct (normal_derivation_atom_sound wfΣ _ hg y hy) as [ty cgy].
  pose proof (normal_atoms_eqb_sound wfΣ Γ nf mf x y
    (tProd na sa sb A B) tx ty hx hy ef) as cxy.
  pose proof (cumul_Trans typing Σ Γ Conv f x y
    (tProd na sa sb A B)
    (typing_closed_context (normal_derivation_typing Σ _ hf)) cfx cxy) as cfy.
  pose proof (cumul_Trans typing Σ Γ Conv f y g
    (tProd na sa sb A B)
    (typing_closed_context (normal_derivation_typing Σ _ hf)) cfy
    (cumul_Sym typing Σ Γ Conv g y (tProd na sa sb A B) cgy)) as cfg.
  pose proof (deep_normal_atomic_retype wfΣ Γ a b A A narg marg
    nA nA sa sa A ha hb ea hat (normal_derivation_typing Σ _ ha)) as cab.
  eapply (normal_app_comparison_step wfΣ Γ na na' sa sa' sb sb'
    A A B B f g a b T);
    [exact hj|exact (cumul_Refl typing Σ Γ Conv A (tSort sa)
      (deep_type_has_type Σ _ _ _ _ hA))|
     exact (cumul_Refl typing Σ (Γ ,, vass na sa A) Conv B (tSort sb)
       (deep_type_has_type Σ _ _ _ _ hB))|
     exact cfg|exact cab|exact ht|exact hu|exact en|exact esa|exact esb].
Qed.

Lemma normal_derivation_neutral_proj_inv {cf : checker_flags}
    {Σ : global_env_ext} {Γ t p ni nparams sp nc T s} :
  normal_derivation Σ (nj_neutral Γ t (nfProj p ni nparams sp nc) T s) ->
  ∑ u params c md id cd pd sr nI nfield,
    t = tProj p u params sp c ×
    ni = normal_instance u ×
    declared_projection Σ p md id cd pd ×
    #|params| = md.(ind_npars) ×
    deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr ×
    deep_args Σ Γ params
      (List.rev (subst_instance u (ind_params md : context))) nparams ×
    normal_derivation Σ
      (nj_neutral Γ c nc (tInd p.(proj_ind) u params) sr) ×
    deep_type Σ Γ
      (subst0 (c :: List.rev params) pd.(proj_type)@[u]) nfield sp ×
    compare_sort Σ Conv (subst_instance_sort u pd.(proj_sort)) sp.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H as ep ei eparams es enc. subst.
  exists u, params, c, mdecl, idecl, cdecl, pdecl, sr, nI, nfield.
  exact (eq_refl, (eq_refl, (d, (e, (h2, (h3, (h4, (h5, c0)))))))).
Qed.

Lemma normal_projection_field_instance_conv {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ pd u v c params su sv :
  cmp_universe_instance (eq_universe Σ) u v ->
  typing Σ Γ (subst0 (c :: List.rev params) pd.(proj_type)@[u]) (tSort su) ->
  typing Σ Γ (subst0 (c :: List.rev params) pd.(proj_type)@[v]) (tSort sv) ->
  eq_sort Σ su sv ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 (c :: List.rev params) pd.(proj_type)@[u])
    (subst0 (c :: List.rev params) pd.(proj_type)@[v]) (tSort su).
Proof.
  intros hi hu hv hs.
  assert (hv' : typing Σ Γ
    (subst0 (c :: List.rev params) pd.(proj_type)@[v]) (tSort su)).
  { eapply type_Cumul;
      [exact hv|
       apply type_Sort; [exact (typing_wf_local hu)|
         exact (typing_wf_sort wfΣ hu)]|].
    apply cumul_Sort;
      [exact (typing_wf_local hu)|exact (typing_wf_sort wfΣ hv)|
       exact (typing_wf_sort wfΣ hu)|now symmetry]. }
  exact (subst_instance_conv (c :: List.rev params) pd.(proj_type)
    (tSort su) hi hu hv').
Qed.

Lemma normal_projection_annotation_alpha {cf : checker_flags}
    {Σ : global_env_ext} Γ p u v params s s' c T :
  typing Σ Γ (tProj p u params s c) T ->
  typing Σ Γ (tProj p v params s' c) T ->
  normal_form_eqb Σ (normal_instance u) (normal_instance v) = true ->
  normal_sort_eqb Σ s s' = true ->
  cumulSpec0 typing Σ Γ Conv
    (tProj p u params s c) (tProj p v params s' c) T.
Proof.
  intros ht hu ei es.
  eapply cumul_Alpha; [exact ht|exact hu|].
  apply normal_instance_eqb_spec in ei.
  apply normal_sort_eqb_spec in es.
  eapply eq_Proj; [exact ei| |exact es|reflexivity].
  clear ht hu.
  induction params as [|a rest ih]; [constructor|].
  constructor; [reflexivity|exact ih].
Qed.

Lemma deep_normal_whnf_construct_nonrecord_shape {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A nA s i k u nargs
    md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal_whnf Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md' id' cd',
    t = tConstruct i k u args ×
    declared_constructor Σ (i, k) md' id' cd' ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md' cd' u)) nargs.
Proof.
  intros hd hp h. dependent destruction h; try discriminate.
  - injection H as hi hki hu hnargs.
    apply normal_instance_injective in hu. subst.
    exists args, mdecl, idecl, cdecl.
    exact (eq_refl, (d, h2)).
  - (* the record rule builds the same node, and the two declarations agree,
       so the two sides disagree on whether the inductive is a record *)
    injection H as hi hki hu hnargs. subst i k.
    exfalso.
    pose proof hd as hdg. pose proof d as hdg'.
    unshelve eapply declared_constructor_to_gen in hdg, hdg'; tea.
    destruct (declared_constructor_inj hdg hdg') as [_ [hid _]].
    rw -hid in hp. rw e in hp. discriminate hp.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_construct_positive_certificate {cf : checker_flags}
    (Σ : global_env_ext) Γ t A nA s i k u nargs :
  k <> 0 ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md id cd T,
    normal_derivation Σ (nj_red_term Γ t (tConstruct i k u args) T s) ×
    declared_constructor Σ (i, k) md id cd ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md cd u)) nargs ×
    typing Σ Γ (tConstruct i k u args) T.
Proof.
  intros hk h. unfold deep_normal in h. depelim h; try discriminate.
  destruct (deep_normal_whnf_construct_positive_shape Σ Γ t' A' nA s
    i k u nargs hk h3) as [args [md [id [cd [et [hd ha]]]]]].
  subst t'.
  exists args, md, id, cd, A'.
  exact (h2, (hd, (ha, normal_derivation_typing Σ _ h3))).
Qed.

Lemma deep_normal_construct_nonrecord_certificate {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ t A nA s i k u nargs
    md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  ∑ args md' id' cd' T,
    normal_derivation Σ (nj_red_term Γ t (tConstruct i k u args) T s) ×
    declared_constructor Σ (i, k) md' id' cd' ×
    deep_args Σ Γ args (List.rev (cstr_telescope i md' cd' u)) nargs ×
    typing Σ Γ (tConstruct i k u args) T.
Proof.
  intros hd hp h. unfold deep_normal in h. depelim h; try discriminate.
  destruct (deep_normal_whnf_construct_nonrecord_shape wfΣ Γ t' A' nA s
    i k u nargs md id cd hd hp h3)
    as [args [md' [id' [cd' [et [hd' ha]]]]]].
  subst t'.
  exists args, md', id', cd', A'.
  exact (h2, (hd', (ha, normal_derivation_typing Σ _ h3))).
Qed.

(** A constructor node compared as a term across bridged contexts.  Both sides
    reduce to a fully applied constructor of the same block, and the arguments
    are compared along the declared telescope. *)
Theorem deep_normal_construct_positive_context_comparison
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) i k u n :
  k <> 0 ->
  args_comparison_sound Σ n ->
  DeepNormalContextComparisonAt Σ (nfConstruct i k (normal_instance u) n).
Proof.
  intros hk hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [e1 eInst].
  apply andb_true_iff in e1 as [ei ek].
  apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst name constructor.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (deep_normal_construct_positive_certificate Σ Γ t A nA s
    i k u n hk ht) as [args [md [id [cd [TL [hrT [hd [ha htL]]]]]]]].
  destruct (deep_normal_construct_positive_certificate Σ Δ w B mA s'
    i k v m2 hk hw) as [args' [md' [id' [cd' [TR [hrW [hd' [hb htR]]]]]]]].
  destruct (typing_construct_origin htL i k u args eq_refl)
    as [mdL [idL [cdL [hdL cu]]]].
  destruct (typing_construct_origin htR i k v args' eq_refl)
    as [mdR [idR [cdR [hdR cv]]]].
  pose proof hd as hdg. pose proof hdL as hdLg.
  pose proof hd' as hdg'. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdg', hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [eMd [eId eCd]].
  subst mdL idL cdL.
  destruct (declared_constructor_inj hdg hdg') as [eMd [eId eCd]].
  subst md' id' cd'.
  destruct (declared_constructor_inj hdg hdRg) as [eMd [eId eCd]].
  subst mdR idR cdR.
  pose proof (normal_constructor_args_retype wfΣ Γ Δ i k u v
    args args' md id cd n m2 TL hm hd cu cv htL eInst ha hb eArgs hat) as hc.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tConstruct i k u args) (tConstruct i k v args') TL TR T s s'
    hm hrT hrW hc hT).
Qed.

Theorem deep_normal_construct_nonrecord_args_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t w A i k u v n m nA mA s s' md id cd :
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) n) A nA s ->
  deep_normal Σ Γ w (nfConstruct i k (normal_instance v) m) A mA s' ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) n)
    (nfConstruct i k (normal_instance v) m) = true ->
  args_comparison_sound Σ n ->
  cumulSpec0 typing Σ Γ Conv t w A.
Proof.
  intros hd hp ht hw e hat.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u n md id cd hd hp ht)
    as [args [mdL [idL [cdL [TL [hrT [hdL [ha htL]]]]]]]].
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ w A mA s'
    i k v m md id cd hd hp hw)
    as [args' [mdR [idR [cdR [TR [hrW [hdR [hb htR]]]]]]]].
  destruct (typing_construct_origin htL i k u args eq_refl)
    as [mdL' [idL' [cdL' [hdL' cu]]]].
  destruct (typing_construct_origin htR i k v args' eq_refl)
    as [mdR' [idR' [cdR' [hdR' cv]]]].
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  pose proof hdL' as hdL'g. pose proof hdR' as hdR'g.
  unshelve eapply declared_constructor_to_gen in hdLg, hdRg, hdL'g, hdR'g; tea.
  destruct (declared_constructor_inj hdLg hdL'g) as [eMd [eId eCd]].
  subst mdL' idL' cdL'.
  destruct (declared_constructor_inj hdLg hdRg) as [eMd [eId eCd]].
  subst mdR idR cdR.
  destruct (declared_constructor_inj hdLg hdR'g) as [eMd [eId eCd]].
  subst mdR' idR' cdR'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 en].
  apply andb_true_iff in e0 as [_ ei].
  pose proof (normal_constructor_args_retype wfΣ Γ Γ i k u v
    args args' mdL idL cdL n m TL
    (normal_ctx_bridge_refl (typing_wf_local htL))
    hdL cu cv htL ei ha hb en hat) as hc.
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htT cT].
  destruct (normal_derivation_atom_sound wfΣ _ hrW) as [hwT cW].
  pose proof (normal_derivation_typing Σ _ ht) as htA.
  pose proof (normal_derivation_typing Σ _ hw) as hwA.
  pose proof (conversion_along_cumul_path Γ Conv t
    (tConstruct i k v args') TL A
    (typing_unique_path wfΣ Γ t _ _ htT htA)
    (cumul_Trans typing Σ Γ Conv t (tConstruct i k u args)
      (tConstruct i k v args') TL
      (typing_closed_context htT) cT hc)) as cToRight.
  pose proof (conversion_along_cumul_path Γ Conv w
    (tConstruct i k v args') TR A
    (typing_unique_path wfΣ Γ w _ _ hwT hwA) cW) as cWRight.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cToRight|].
  now apply cumul_Sym.
Qed.

Theorem deep_normal_construct_nonrecord_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t w A i k u v n m nA mA s s' md id cd :
  NormalArgPairSound Σ ->
  declared_constructor Σ (i, k) md id cd ->
  eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) n) A nA s ->
  deep_normal Σ Γ w (nfConstruct i k (normal_instance v) m) A mA s' ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) n)
    (nfConstruct i k (normal_instance v) m) = true ->
  cumulSpec0 typing Σ Γ Conv t w A.
Proof.
  intros hPair hd hp ht hw e.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u n md id cd hd hp ht)
    as [args [mdL [idL [cdL [TL [hrT [hdL [ha htL]]]]]]]].
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ w A mA s'
    i k v m md id cd hd hp hw)
    as [args' [mdR [idR [cdR [TR [hrW [hdR [hb htR]]]]]]]].
  destruct (typing_construct_origin htL i k u args eq_refl)
    as [mdL' [idL' [cdL' [hdL' cu]]]].
  destruct (typing_construct_origin htR i k v args' eq_refl)
    as [mdR' [idR' [cdR' [hdR' cv]]]].
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  pose proof hdL' as hdL'g. pose proof hdR' as hdR'g.
  unshelve eapply declared_constructor_to_gen in hdLg, hdRg, hdL'g, hdR'g; tea.
  destruct (declared_constructor_inj hdLg hdL'g) as [eMd [eId eCd]].
  subst mdL' idL' cdL'.
  destruct (declared_constructor_inj hdLg hdRg) as [eMd [eId eCd]].
  subst mdR idR cdR.
  destruct (declared_constructor_inj hdLg hdR'g) as [eMd [eId eCd]].
  subst mdR' idR' cdR'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 en].
  apply andb_true_iff in e0 as [_ ei].
  pose proof (normal_constructor_comparison_step wfΣ Γ i k u v
    args args' mdL idL cdL n m TL hPair hdL cu cv htL ei ha hb en) as hc.
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htT cT].
  destruct (normal_derivation_atom_sound wfΣ _ hrW) as [hwT cW].
  pose proof (normal_derivation_typing Σ _ ht) as htA.
  pose proof (normal_derivation_typing Σ _ hw) as hwA.
  pose proof (conversion_along_cumul_path Γ Conv t
    (tConstruct i k v args') TL A
    (typing_unique_path wfΣ Γ t _ _ htT htA)
    (cumul_Trans typing Σ Γ Conv t (tConstruct i k u args)
      (tConstruct i k v args') TL
      (typing_closed_context htT) cT hc)) as cToRight.
  pose proof (conversion_along_cumul_path Γ Conv w
    (tConstruct i k v args') TR A
    (typing_unique_path wfΣ Γ w _ _ hwT hwA) cW) as cWRight.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cToRight|].
  now apply cumul_Sym.
Qed.

Theorem deep_normal_construct_positive_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t w A i k u v n m nA mA s s' :
  NormalArgPairSound Σ ->
  k <> 0 ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) n) A nA s ->
  deep_normal Σ Γ w (nfConstruct i k (normal_instance v) m) A mA s' ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) n)
    (nfConstruct i k (normal_instance v) m) = true ->
  cumulSpec0 typing Σ Γ Conv t w A.
Proof.
  intros hPair hk ht hw e.
  destruct (deep_normal_construct_positive_certificate Σ Γ t A nA s
    i k u n hk ht) as [args [md [id [cd [TL [hrT [hd [ha htL]]]]]]]].
  destruct (deep_normal_construct_positive_certificate Σ Γ w A mA s'
    i k v m hk hw) as [args' [md' [id' [cd' [TR [hrW [hd' [hb htR]]]]]]]].
  destruct (typing_construct_origin htL i k u args eq_refl)
    as [mdL [idL [cdL [hdL cu]]]].
  destruct (typing_construct_origin htR i k v args' eq_refl)
    as [mdR [idR [cdR [hdR cv]]]].
  pose proof hd as hdg. pose proof hdL as hdLg.
  pose proof hd' as hdg'. pose proof hdR as hdRg.
  unshelve eapply declared_constructor_to_gen in hdg, hdLg, hdg', hdRg; tea.
  destruct (declared_constructor_inj hdg hdLg) as [eMd [eId eCd]].
  subst mdL idL cdL.
  destruct (declared_constructor_inj hdg hdg') as [eMd [eId eCd]].
  subst md' id' cd'.
  destruct (declared_constructor_inj hdg hdRg) as [eMd [eId eCd]].
  subst mdR idR cdR.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 en].
  apply andb_true_iff in e0 as [_ ei].
  pose proof (normal_constructor_comparison_step wfΣ Γ i k u v
    args args' md id cd n m TL hPair hd cu cv htL ei ha hb en) as hc.
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htT cT].
  destruct (normal_derivation_atom_sound wfΣ _ hrW) as [hwT cW].
  pose proof (normal_derivation_typing Σ _ ht) as htA.
  pose proof (normal_derivation_typing Σ _ hw) as hwA.
  pose proof (conversion_along_cumul_path Γ Conv t
    (tConstruct i k v args') TL A
    (typing_unique_path wfΣ Γ t _ _ htT htA)
    (cumul_Trans typing Σ Γ Conv t (tConstruct i k u args)
      (tConstruct i k v args') TL
      (typing_closed_context htT) cT hc)) as cToRight.
  pose proof (conversion_along_cumul_path Γ Conv w
    (tConstruct i k v args') TR A
    (typing_unique_path wfΣ Γ w _ _ hwT hwA) cW) as cWRight.
  eapply cumul_Trans; [exact (typing_closed_context htA)|exact cToRight|].
  now apply cumul_Sym.
Qed.

Lemma deep_normal_ind_reduction_certificate {cf : checker_flags}
    (Σ : global_env_ext) Γ t A nA s i u nargs :
  deep_normal Σ Γ t (nfInd i (normal_instance u) nargs) A nA s ->
  ∑ t' args S,
    normal_derivation Σ (nj_red_type Γ A (tSort S) s) ×
    normal_derivation Σ (nj_red_term Γ t t' (tSort S) s) ×
    t' = tInd i u args ×
    deep_normal_whnf Σ Γ t'
      (nfInd i (normal_instance u) nargs) (tSort S) (nfSort S) s.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate.
  destruct (deep_normal_whnf_ind_shape Σ Γ t' A' nA s i u nargs h3)
    as [args [S [et [eA en]]]].
  subst t' A' nA.
  exists (tInd i u args), args, S.
  repeat split; try assumption; reflexivity.
Qed.

Lemma deep_normal_whnf_lambda_inv {cf : checker_flags}
    (Σ : global_env_ext) Γ f T nT S r sa sb nDom nCod nBody :
  deep_normal_whnf Σ Γ f
    (nfLambda r sa sb nDom nCod nBody) T nT S ->
  ∑ na Dom Cod,
    T = tProd na sa sb Dom Cod ×
    nT = nfProd r sa sb nDom nCod ×
    na.(binder_relevance) = r ×
    typing Σ Γ f (tProd na sa sb Dom Cod) ×
    typing Σ Γ (tProd na sa sb Dom Cod) (tSort S) ×
    normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ×
    deep_type Σ Γ Dom nDom sa ×
    deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ×
    deep_normal Σ (Γ ,, vass na sa Dom)
      (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
      nBody Cod nCod sb.
Proof.
  intro h. dependent destruction h; try discriminate.
  - injection H as hr hsa hsb hnDom hnCod hnBody.
    subst r sa sb nDom nCod nBody.
    exists na, A, B. repeat split; try reflexivity; try assumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Theorem deep_normal_whnf_lambda_fragment_body_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ f g TL TR nTL nTR S S' r r' sa sb sa' sb'
      nDom nCod nBody mDom mCod mBody :
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nDom nCod nBody) TL nTL S ->
  deep_normal_whnf Σ Γ g (nfLambda r' sa' sb' mDom mCod mBody) TR nTR S' ->
  TL = TR ->
  normal_form_eqb Σ (nfLambda r sa sb nDom nCod nBody)
    (nfLambda r' sa' sb' mDom mCod mBody) = true ->
  ((∑ atom, normal_atom nBody = Some atom) +
    (∑ p, nBody = nfProof p)) ->
  cumulSpec0 typing Σ Γ Conv f g TL.
Proof.
  intros hl hr eType e hBodyAtom.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f TL nTL S
    r sa sb nDom nCod nBody hl)
    as [na [Dom [Cod [eTL [eNL [er [tf [tPi [eS
      [hDom [hCod hBody]]]]]]]]]]].
  destruct (deep_normal_whnf_lambda_inv Σ Γ g TR nTR S'
    r' sa' sb' mDom mCod mBody hr)
    as [na' [Dom' [Cod' [eTR [eNR [er' [tg [tPi'
      [eS' [hDom' [hCod' hBody']]]]]]]]]]].
  assert (ePi : tProd na sa sb Dom Cod = tProd na' sa' sb' Dom' Cod')
    by congruence.
  inversion ePi; subst.
  rename na' into na, sa' into sa, sb' into sb, Dom' into Dom, Cod' into Cod.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ eBody].
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Γ ,, vass na sa Dom) Cod nCod sb hCod)) as hwCod.
  pose proof (All_local_env_tip hwCod).2 as hj.
  pose proof (deep_normal_comparison_sound_atomic_or_proof wfΣ
    (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0))
    Cod nBody mBody nCod mCod sb sb
    hBody hBody' eBody hBodyAtom) as cBody.
  eapply cumul_η_fun; [exact hj|exact (deep_type_has_type Σ _ _ _ _ hCod)|
    exact tf|exact tg|exact cBody].
Qed.

Theorem deep_normal_whnf_lambda_atomic_body_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ f g TL TR nTL nTR S S' r r' sa sb sa' sb'
      nDom nCod nBody mDom mCod mBody :
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nDom nCod nBody) TL nTL S ->
  deep_normal_whnf Σ Γ g (nfLambda r' sa' sb' mDom mCod mBody) TR nTR S' ->
  TL = TR ->
  normal_form_eqb Σ (nfLambda r sa sb nDom nCod nBody)
    (nfLambda r' sa' sb' mDom mCod mBody) = true ->
  (∑ atom, normal_atom nBody = Some atom) ->
  cumulSpec0 typing Σ Γ Conv f g TL.
Proof.
  intros hl hr eType e hat.
  eapply (deep_normal_whnf_lambda_fragment_body_sound wfΣ);
    [exact hl|exact hr|exact eType|exact e|].
  left. exact hat.
Qed.

Lemma deep_normal_lambda_reduction_certificate {cf : checker_flags}
    (Σ : global_env_ext) Γ f A nA S r sa sb nDom nCod nBody :
  deep_normal Σ Γ f (nfLambda r sa sb nDom nCod nBody) A nA S ->
  ∑ f' T,
    normal_derivation Σ (nj_red_term Γ f f' T S) ×
    deep_normal_whnf Σ Γ f' (nfLambda r sa sb nDom nCod nBody) T nA S.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate.
  exists t', A'. split; assumption.
Qed.

Definition normal_lambda_common_reducts {cf : checker_flags}
    (Σ : global_env_ext) Γ f g S S' r r' sa sb sa' sb'
      nDom nCod nBody mDom mCod mBody nA mA : Type :=
  ∑ f' g' T,
    normal_derivation Σ (nj_red_term Γ f f' T S) ×
    normal_derivation Σ (nj_red_term Γ g g' T S') ×
    deep_normal_whnf Σ Γ f' (nfLambda r sa sb nDom nCod nBody) T nA S ×
    deep_normal_whnf Σ Γ g' (nfLambda r' sa' sb' mDom mCod mBody) T mA S'.

Theorem deep_normal_lambda_fragment_body_common_type_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ f g A nA mA S S' r r' sa sb sa' sb'
      nDom nCod nBody mDom mCod mBody :
  deep_normal Σ Γ f (nfLambda r sa sb nDom nCod nBody) A nA S ->
  deep_normal Σ Γ g (nfLambda r' sa' sb' mDom mCod mBody) A mA S' ->
  normal_form_eqb Σ (nfLambda r sa sb nDom nCod nBody)
    (nfLambda r' sa' sb' mDom mCod mBody) = true ->
  ((∑ atom, normal_atom nBody = Some atom) +
    (∑ p, nBody = nfProof p)) ->
  normal_lambda_common_reducts Σ Γ f g S S' r r' sa sb sa' sb'
    nDom nCod nBody mDom mCod mBody nA mA ->
  cumulSpec0 typing Σ Γ Conv f g A.
Proof.
  intros hf hg e hat [f' [g' [T [hrF [hrG [hF hG]]]]]].
  pose proof (deep_normal_whnf_lambda_fragment_body_sound wfΣ
    Γ f' g' T T nA mA S S' r r' sa sb sa' sb'
    nDom nCod nBody mDom mCod mBody hF hG eq_refl e hat) as cMid.
  destruct (normal_derivation_atom_sound wfΣ _ hrF) as [tfT cF].
  destruct (normal_derivation_atom_sound wfΣ _ hrG) as [tgT cG].
  pose proof (normal_derivation_typing Σ _ hf) as tfA.
  pose proof (normal_derivation_typing Σ _ hg) as tgA.
  pose proof (conversion_along_cumul_path Γ Conv f g' T A
    (typing_unique_path wfΣ Γ f _ _ tfT tfA)
    (cumul_Trans typing Σ Γ Conv f f' g' T
      (typing_closed_context tfT) cF cMid)) as cToRight.
  pose proof (conversion_along_cumul_path Γ Conv g g' T A
    (typing_unique_path wfΣ Γ g _ _ tgT tgA) cG) as cGRight.
  eapply cumul_Trans; [exact (typing_closed_context tfA)|exact cToRight|].
  now apply cumul_Sym.
Qed.

Lemma normal_eta_body_typing {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na sa sb Dom Cod nCod f :
  deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ->
  typing Σ Γ f (tProd na sa sb Dom Cod) ->
  typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod)
      (lift0 1 f) (tRel 0)) Cod.
Proof.
  intros hCod hf.
  pose proof (deep_type_has_type Σ _ _ _ _ hCod) as tCod.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (weakening Σ Γ [vass na sa Dom] f
    (tProd na sa sb Dom Cod) wfΣ hw hf) as hfLift.
  cbn in hfLift.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hw eq_refl) as hRel.
  cbn in hRel.
  assert (eCod : (lift 1 1 Cod){0 := tRel 0} = Cod).
  { unfold subst1. change 1 with (Datatypes.S 0) at 2.
    rw (subst_reli_lift_id 0 0 Cod (le_n 0)). apply lift0_id. }
  replace Cod with ((lift 1 1 Cod){0 := tRel 0}) at 2 by now rw eCod.
  eapply type_App; [exact hjLift|exact tCodLift|exact hfLift|exact hRel].
Qed.

Lemma normal_eta_app_component_transport {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na sa sb Dom Dom' Cod Cod' nCod g :
  deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ->
  typing Σ Γ g (tProd na sa sb Dom Cod) ->
  cumulSpec0 typing Σ Γ Conv Dom Dom' (tSort sa) ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv Cod Cod' (tSort sb) ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0))
    (tApp na sa sb (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0)) Cod.
Proof.
  intros hCod hg cDom cCod.
  pose proof (deep_type_has_type Σ _ _ _ _ hCod) as tCod.
  pose proof (typing_wf_local tCod) as hw.
  pose proof (weakening_typing (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw tCod) as tCodLift.
  cbn in tCodLift.
  pose proof (All_local_env_tip (typing_wf_local tCodLift)).2 as hjLift.
  pose proof (weakening Σ Γ [vass na sa Dom] g
    (tProd na sa sb Dom Cod) wfΣ hw hg) as hgLift.
  cbn in hgLift.
  pose proof (type_Rel Σ _ 0 (vass na sa Dom) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (weakening_cumulSpec0_0 (wfΣ := wfΣ)
    (Γ' := [vass na sa Dom]) hw (typing_closed_context hg) cDom)
    as cDomLift.
  cbn in cDomLift.
  pose proof (weakening_cumulSpec0 (wfΣ := wfΣ)
    (Γ := Γ) (Γ' := [vass na sa Dom])
    (Γ'' := [vass na sa Dom]) hw (typing_closed_context tCod) cCod)
    as cCodLift.
  cbn in cCodLift.
  assert (eCod : (lift 1 1 Cod){0 := tRel 0} = Cod).
  { unfold subst1. change 1 with (Datatypes.S 0) at 2.
    rw (subst_reli_lift_id 0 0 Cod (le_n 0)). apply lift0_id. }
  replace Cod with ((lift 1 1 Cod){0 := tRel 0}) at 2 by now rw eCod.
  eapply cumul_App; [exact hjLift|exact cDomLift|exact cCodLift|
    exact (cumul_Refl typing Σ _ Conv _ _ hgLift)|
    exact (cumul_Refl typing Σ _ Conv _ _ hRel)].
Qed.

Lemma normal_eta_app_annotation_alpha {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sb sa' sb' Dom Dom' Cod Cod' nCod g :
  deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv Cod Cod' (tSort sb) ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  typing Σ (Γ ,, vass na sa Dom)
    (tApp na sa sb (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod ->
  typing Σ (Γ ,, vass na sa Dom)
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod' ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod.
Proof.
  intros hCod cCod er eSA eSB hInter hActual.
  assert (hActualCod : typing Σ (Γ ,, vass na sa Dom)
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod).
  { eapply type_Cumul; [exact hActual|
      exact (deep_type_has_type Σ _ _ _ _ hCod)|].
    now apply cumul_Sym. }
  eapply cumul_Alpha; [exact hInter|exact hActualCod|].
  constructor; [exact er|now apply normal_sort_eqb_spec|
    now apply normal_sort_eqb_spec|reflexivity|reflexivity|
    reflexivity|reflexivity].
Qed.

Lemma normal_lambda_eta_from_components {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ na na' sa sb sa' sb' Dom Dom' Cod Cod' nCod f g S S' :
  typing Σ Γ f (tProd na sa sb Dom Cod) ->
  typing Σ Γ g (tProd na' sa' sb' Dom' Cod') ->
  typing Σ Γ (tProd na sa sb Dom Cod) (tSort S) ->
  typing Σ Γ (tProd na' sa' sb' Dom' Cod') (tSort S') ->
  deep_type Σ (Γ ,, vass na sa Dom) Cod nCod sb ->
  eq_binder_annot na na' ->
  normal_sort_eqb Σ sa sa' = true ->
  normal_sort_eqb Σ sb sb' = true ->
  normal_sort_eqb Σ S (Sort.sort_of_product sa sb) = true ->
  normal_sort_eqb Σ S' (Sort.sort_of_product sa' sb') = true ->
  cumulSpec0 typing Σ Γ Conv Dom Dom' (tSort sa) ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv Cod Cod' (tSort sb) ->
  typing Σ (Γ ,, vass na sa Dom)
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod' ->
  cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod)
      (lift0 1 f) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod')
      (lift0 1 g) (tRel 0)) Cod ->
  cumulSpec0 typing Σ Γ Conv f g (tProd na sa sb Dom Cod).
Proof.
  intros tf tg tPi tPi' hCod er eSA eSB eS eS' cDom cCod
    tActual cBody.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hCod)) as hwL.
  pose proof (All_local_env_tip hwL).2 as hj.
  pose proof (normal_product_comparison_from_components wfΣ
    hj tPi tPi' hCod er cDom cCod eSA eSB eS eS') as cPi.
  assert (tgLeft : typing Σ Γ g (tProd na sa sb Dom Cod)).
  { eapply type_Cumul; [exact tg|exact tPi|now apply cumul_Sym]. }
  pose proof (normal_eta_app_component_transport wfΣ Γ na sa sb
    Dom Dom' Cod Cod' nCod g hCod tgLeft cDom cCod) as cComponents.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cComponents).2 as tIntermediate.
  pose proof (normal_eta_app_annotation_alpha wfΣ Γ na na'
    sa sb sa' sb' Dom Dom' Cod Cod' nCod g
    hCod cCod er eSA eSB tIntermediate tActual) as cAlpha.
  assert (cCanonical : cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod).
  { pose proof (cumul_typing wfΣ _ _ _ _ _ cBody).1 as tBody.
    eapply cumul_Trans; [exact (typing_closed_context tBody)|exact cBody|].
    eapply cumul_Trans; [exact (typing_closed_context tBody)|
      now apply cumul_Sym|now apply cumul_Sym]. }
  eapply cumul_η_fun; [exact hj|exact (deep_type_has_type Σ _ _ _ _ hCod)|
    exact tf|exact tgLeft|exact cCanonical].
Qed.

Lemma deep_neutral_rel_context_comparison
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) i :
  DeepNeutralContextComparisonAt Σ (nfRel i).
Proof.
  intros Γ Δ t u A B s s' m hm ht hu e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply Nat.eqb_eq in e. subst index.
  destruct (normal_derivation_atom_sound wfΣ _ ht (tRel i) eq_refl)
    as [htRel cT].
  destruct (normal_derivation_atom_sound wfΣ _ hu (tRel i) eq_refl)
    as [huRel cU].
  pose proof (normal_ctx_bridge_typing wfΣ hm huRel) as huRelΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cU) as cUΓ.
  pose proof (conversion_along_cumul_path Γ Conv u (tRel i) B A
    (typing_unique_path wfΣ Γ (tRel i) B A huRelΓ htRel) cUΓ) as cUA.
  eapply cumul_Trans; [exact (typing_closed_context htRel)|exact cT|].
  now apply cumul_Sym.
Qed.

Lemma normal_neutral_const_context_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ f g A B s s' c u v :
  normal_ctx_bridge Σ Γ Δ ->
  normal_derivation Σ (nj_neutral Γ f (nfConst c (normal_instance u)) A s) ->
  normal_derivation Σ (nj_neutral Δ g (nfConst c (normal_instance v)) B s') ->
  normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true ->
  cumulSpec0 typing Σ Γ Conv f g A.
Proof.
  intros hm hf hg e.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [_ ei].
  apply normal_instance_eqb_spec in ei.
  assert (ef : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  assert (eg : normal_atom (nfConst c (normal_instance v)) = Some (tConst c v))
    by (cbn [normal_atom]; now rw read_normal_instance_encode).
  destruct (normal_derivation_atom_sound wfΣ _ hf (tConst c u) ef)
    as [hConstU cF].
  destruct (normal_derivation_atom_sound wfΣ _ hg (tConst c v) eg)
    as [hConstV cG].
  destruct (ept_Const_consistent hConstU) as [declU [hdU cu]].
  destruct (ept_Const_consistent hConstV) as [declV [hdV cv]].
  pose proof hdU as hdUg. pose proof hdV as hdVg.
  unshelve eapply declared_constant_to_gen in hdUg, hdVg; tea.
  pose proof (declared_constant_inj declU declV hdUg hdVg) as heq.
  subst declV.
  assert (cConst : cumulSpec0 typing Σ Γ Conv (tConst c u) (tConst c v)
    declU.(cst_type)@[u]).
  { eapply cumul_Const; [exact (typing_wf_local hConstU)|exact hdU|
      exact cu|exact cv|exact ei]. }
  pose proof (conversion_along_cumul_path Γ Conv (tConst c u) (tConst c v)
    _ A (typing_unique_path wfΣ Γ (tConst c u) _ A
      (cumul_typing wfΣ _ _ _ _ _ cConst).1 hConstU) cConst) as cConstA.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cConstA).2 as hConstVA.
  pose proof (normal_ctx_bridge_typing wfΣ hm hConstV) as hConstVΓ.
  pose proof (normal_ctx_bridge_cumul wfΣ hm cG) as cGΓ.
  pose proof (conversion_along_cumul_path Γ Conv g (tConst c v) B A
    (typing_unique_path wfΣ Γ (tConst c v) B A hConstVΓ hConstVA)
    cGΓ) as cGA.
  eapply cumul_Trans; [exact (typing_closed_context hConstU)|exact cF|].
  eapply cumul_Trans; [exact (typing_closed_context hConstU)|exact cConstA|].
  now apply cumul_Sym.
Qed.

Lemma deep_neutral_const_context_comparison
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) c u :
  DeepNeutralContextComparisonAt Σ (nfConst c (normal_instance u)).
Proof.
  intros Γ Δ f g A B s s' m hm hf hg e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [ec ei].
  apply eqb_eq in ec. subst name.
  destruct (normal_instance_eqb_shape Σ u _ ei) as [v ->].
  assert (e' : normal_form_eqb Σ (nfConst c (normal_instance u))
    (nfConst c (normal_instance v)) = true).
  { cbn [normal_form_eqb]. now rw eqb_refl ei. }
  exact (normal_neutral_const_context_sound wfΣ Γ Δ f g A B s s'
    c u v hm hf hg e').
Qed.

Theorem normal_neutral_app_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u r r' sa sa' sb sb' nf mf nDom mDom nCod mCod nArg mArg T T' s s' :
  DeepTypeContextComparisonAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepNeutralContextComparisonAt Σ nf ->
  DeepNormalContextComparisonAt Σ nArg ->
  normal_ctx_bridge Σ Γ Δ ->
  normal_derivation Σ
    (nj_neutral Γ t (nfApp r sa sb nf nDom nCod nArg) T s) ->
  normal_derivation Σ
    (nj_neutral Δ u (nfApp r' sa' sb' mf mDom mCod mArg) T' s') ->
  normal_form_eqb Σ (nfApp r sa sb nf nDom nCod nArg)
    (nfApp r' sa' sb' mf mDom mCod mArg) = true ->
  cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hDomain hCodomain hFunction hArgument hm hl hr e.
  destruct (normal_derivation_neutral_app_inv hl)
    as [na [A [B [f [a [S [-> [er [hj [hf [hA [hB ha]]]]]]]]]]]].
  destruct (normal_derivation_neutral_app_inv hr)
    as [na' [A' [B' [g [b [S' [-> [er' [hj' [hg [hA' [hB' hb]]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eArg].
  apply andb_true_iff in e0 as [e0 eCod].
  apply andb_true_iff in e0 as [e0 eDom].
  apply andb_true_iff in e0 as [e0 eFn].
  apply andb_true_iff in e0 as [e0 eSB].
  apply andb_true_iff in e0 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (normal_derivation_typing Σ _ hl) as ht.
  pose proof (typing_wf_local ht) as hwΓ.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB)) as hwL.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hB')) as hwR.
  pose proof (hDomain Γ Δ A A' mDom sa sa' hm hA hA' eDom) as cA.
  assert (en : eq_binder_annot na na').
  { unfold eq_binder_annot. rw er er'. exact eRel. }
  pose proof (normal_ctx_bridge_vass wfΣ hm hwL hwR en cA eSA) as hmCod.
  pose proof (hCodomain (Γ ,, vass na sa A) (Δ ,, vass na' sa' A')
    B B' mCod sb sb' hmCod hB hB' eCod) as cB.
  pose proof (hFunction Γ Δ f g (tProd na sa sb A B)
    (tProd na' sa' sb' A' B') S S' mf hm hf hg eFn) as cF.
  pose proof (hArgument Γ Δ a b A A' mArg nDom mDom
    sa sa' A hm ha hb eArg (normal_derivation_typing Σ _ ha)) as cArg.
  assert (huOwnΔ : typing Σ Δ
    (tApp na' sa' sb' A' B' g b) (B'{0 := b})).
  { eapply type_App; [exact hj'|exact (deep_type_has_type Σ _ _ _ _ hB')|
      exact (normal_derivation_typing Σ _ hg)|
      exact (normal_derivation_typing Σ _ hb)]. }
  pose proof (normal_ctx_bridge_typing wfΣ hm huOwnΔ) as huOwn.
  exact (normal_app_comparison_step_of_result_conv wfΣ Γ na na'
    sa sa' sb sb' A A' B B' f g a b T
    hj (deep_type_has_type Σ _ _ _ _ hB) cA cB cF cArg
    ht huOwn en eSA eSB).
Qed.

Theorem deep_neutral_app_context_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    r sa sb nf nDom nCod nArg :
  DeepTypeContextComparisonAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepNeutralContextComparisonAt Σ nf ->
  DeepNormalContextComparisonAt Σ nArg ->
  DeepNeutralContextComparisonAt Σ (nfApp r sa sb nf nDom nCod nArg).
Proof.
  intros hDomain hCodomain hFunction hArgument.
  intros Γ Δ t u A B s s' m hm ht hu e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  exact (normal_neutral_app_comparison_step wfΣ Γ Δ t u
    r r0 sa domain_sort sb codomain_sort nf m1 nDom m2 nCod m3 nArg m4
    A B s s' hDomain hCodomain hFunction hArgument hm ht hu e).
Qed.

(** The inductive case at the type level, with the right instance recovered
    from the comparison rather than given. *)
Theorem deep_type_ind_args_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) i u n :
  args_comparison_sound Σ n ->
  DeepTypeContextComparisonAt Σ (nfInd i (normal_instance u) n).
Proof.
  intros hat Γ Δ A B m S S' hm hA hB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [ei eInst].
  apply eqb_eq in ei. subst name.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  exact (deep_type_ind_args_context_sound wfΣ Γ Δ A B i u v n m2 S S'
    hm hA hB e hat).
Qed.

(** A neutral comparison also settles the type judgment: a type whose form is
    neutral reduces to a neutral at a sort, and the sort the type derivation
    records is the one the conversion is retyped at. *)
Theorem deep_type_of_neutral_context_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  neutral_nf n = true ->
  DeepNeutralContextComparisonAt Σ n ->
  DeepTypeContextComparisonAt Σ n.
Proof.
  intros hn hNeutral Γ Δ A B m S S' hm hA hB e.
  unfold deep_type in hA. depelim hA.
  eapply (deep_type_reduction_comparison_step wfΣ hm hA1 hA2 hB e).
  intros Δ0 X p R hm0 hX ep.
  destruct (deep_type_whnf_neutral_inv Γ A' n S hn hA2)
    as [sL [UL [hNL eL]]].
  destruct (deep_type_whnf_neutral_inv Δ0 X p R
    (neutral_nf_eqb Σ n p hn ep) hX) as [sR [UR [hNR eR]]].
  pose proof (hNeutral Γ Δ0 A' X (tSort sL) (tSort sR) UL UR p
    hm0 hNL hNR ep) as cMid.
  exact (normal_conversion_retype_sort wfΣ
    (normal_derivation_type_sorting Σ _ hA2) cMid).
Qed.

(** A product type compared from the comparisons of its components, which is
    the type-level counterpart of the abstraction case. *)
Theorem deep_type_product_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) r sa sb nDom nCod :
  DeepTypeContextComparisonAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepTypeContextComparisonAt Σ (nfProd r sa sb nDom nCod).
Proof.
  intros hDomain hCodomain Γ Δ A B m S S' hm hA hB e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  destruct (deep_type_reduction_certificate Σ Γ A
    (nfProd r sa sb nDom nCod) S hA) as [A' [hr hAwh]].
  eapply (deep_type_reduction_comparison_step wfΣ hm hr hAwh hB e).
  intros Δ1 X p R hm1 hX ep.
  destruct p; cbn [normal_form_eqb] in ep; try discriminate.
  destruct (deep_type_whnf_product_inv Γ A' r sa sb nDom nCod S hAwh)
    as [na [Dom [Cod [-> [er [hProd [eS [hDom hCod]]]]]]]].
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Γ ,, vass na sa Dom) Cod nCod sb hCod)) as hwCod.
  pose proof (All_local_env_tip hwCod).2 as hj.
  eapply (deep_type_product_whnf_comparison_step wfΣ hm1 hj hProd
    hDom hCod eS hX).
  - now rw er.
  - intros Δ2 Y q U hm2 hY eqY.
    exact (hDomain Γ Δ2 Dom Y q sa U hm2 hDom hY eqY).
  - intros Δ2 Y q U hm2 hY eqY.
    exact (hCodomain (Γ ,, vass na sa Dom) Δ2 Cod Y q sb U
      hm2 hCod hY eqY).
Qed.

(** An inductive node compared as a term: both sides reduce to a fully applied
    inductive, and the comparison of the two as types carries over. *)
Theorem deep_normal_ind_args_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) i u n :
  args_comparison_sound Σ n ->
  DeepNormalContextComparisonAt Σ (nfInd i (normal_instance u) n).
Proof.
  intros hat Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eArgs].
  apply andb_true_iff in e0 as [ei eInst].
  apply eqb_eq in ei. subst name.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (deep_normal_ind_reduction_certificate Σ Γ t A nA s i u n ht)
    as [t' [args [S [hrA [hrT [-> hW]]]]]].
  destruct (deep_normal_ind_reduction_certificate Σ Δ w B mA s' i v m2 hw)
    as [w' [args' [S' [hrB [hrW [-> hW']]]]]].
  pose proof (deep_type_whnf_to_type Σ Γ (tInd i u args)
    (nfInd i (normal_instance u) n) S (dn_whnf_ind Σ Γ i u args)
    (deep_normal_whnf_ind_as_type Σ Γ i u args S s n hW)) as hA.
  pose proof (deep_type_whnf_to_type Σ Δ (tInd i v args')
    (nfInd i (normal_instance v) m2) S' (dn_whnf_ind Σ Δ i v args')
    (deep_normal_whnf_ind_as_type Σ Δ i v args' S' s' m2 hW')) as hB.
  pose proof (deep_type_ind_args_context_sound wfΣ Γ Δ
    (tInd i u args) (tInd i v args') i u v n m2 S S'
    hm hA hB e hat) as cInd.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tInd i u args) (tInd i v args') (tSort S) (tSort S') T s s'
    hm hrT hrW cInd hT).
Qed.

(** A product compared as a term, by the same route. *)
Theorem deep_normal_product_context_comparison
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    r sa sb nDom nCod :
  DeepTypeContextComparisonAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepNormalContextComparisonAt Σ (nfProd r sa sb nDom nCod).
Proof.
  intros hDom hCod Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  destruct (deep_normal_product_reduction_certificate Σ Γ t A nA s
    r sa sb nDom nCod ht)
    as [t' [na [Dom [Cod [S [hrA [hrT [-> [er hW]]]]]]]]].
  destruct (deep_normal_product_reduction_certificate Σ Δ w B mA s'
    r0 domain_sort codomain_sort m1 m2 hw)
    as [w' [na' [Dom' [Cod' [S' [hrB [hrW [-> [er' hW']]]]]]]]].
  subst r r0.
  pose proof (deep_normal_whnf_product_as_type Σ Γ na sa sb Dom Cod
    S s nDom nCod hW) as hA.
  pose proof (deep_normal_whnf_product_as_type Σ Δ na'
    domain_sort codomain_sort Dom' Cod' S' s' m1 m2 hW') as hB.
  pose proof (deep_type_product_context_comparison wfΣ
    na.(binder_relevance) sa sb nDom nCod hDom hCod
    Γ Δ (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod')
    (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S S'
    hm
    (deep_type_whnf_to_type Σ Γ (tProd na sa sb Dom Cod)
      (nfProd na.(binder_relevance) sa sb nDom nCod) S
      (dn_whnf_prod Σ Γ na sa sb Dom Cod) hA)
    (deep_type_whnf_to_type Σ Δ
      (tProd na' domain_sort codomain_sort Dom' Cod')
      (nfProd na'.(binder_relevance) domain_sort codomain_sort m1 m2) S'
      (dn_whnf_prod Σ Δ na' domain_sort codomain_sort Dom' Cod') hB)
    e) as cProd.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (tProd na sa sb Dom Cod)
    (tProd na' domain_sort codomain_sort Dom' Cod')
    (tSort S) (tSort S') T s s' hm hrT hrW cProd hT).
Qed.

(** A neutral comparison lifts to the normal judgment without any restriction
    on the contexts or on the types: each side's reduction certificate carries
    the typing of its source, and uniqueness of typing moves the conversion
    from the neutral's own type to the one the caller asks for. *)
Theorem deep_normal_of_neutral_context_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) n :
  neutral_nf n = true ->
  DeepNeutralContextComparisonAt Σ n ->
  DeepNormalContextComparisonAt Σ n.
Proof.
  intros hn hNeutral Γ Δ t u A B m nA mA s s' T hm ht hu e hT.
  pose proof (neutral_nf_eqb Σ n m hn e) as hmNeutral.
  destruct (deep_normal_neutral_reduction_certificate Σ Γ t n A nA s hn ht)
    as [t' [TL [AL [nAL [sAL [hrT [hL [hAL eAL]]]]]]]].
  destruct (deep_normal_neutral_reduction_certificate Σ Δ u m B mA s'
    hmNeutral hu) as [u' [TR [AR [nAR [sAR [hrU [hR [hAR eAR]]]]]]]].
  destruct (normal_derivation_atom_sound wfΣ _ hrT) as [htTL cT].
  pose proof (hNeutral Γ Δ t' u' AL AR sAL sAR m hm hL hR e) as cMid.
  pose proof (normal_derivation_typing Σ _ hL) as htAL.
  pose proof (cumul_typing wfΣ _ _ _ _ _ cT).2 as htTL'.
  pose proof (conversion_along_cumul_path Γ Conv t' u' AL TL
    (typing_unique_path wfΣ Γ t' AL TL htAL htTL') cMid) as cMidTL.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t u t' u'
    TL TR T s s' hm hrT hrU cMidTL hT).
Qed.

(** Proof irrelevance across bridged contexts.  The right proof is retyped at
    the left proposition, which the conversion of the two propositions
    provides. *)
Lemma deep_normal_proof_context_retype_of_type_conv {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ t u A B p q nA mA sa sb T :
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfProof p) A nA sa ->
  deep_normal Σ Δ u (nfProof q) B mA sb ->
  cumulSpec0 typing Σ Γ Conv A B (tSort sProp) ->
  typing Σ Γ t T -> cumulSpec0 typing Σ Γ Conv t u T.
Proof.
  intros hm ht hu cAB hT.
  pose proof (normal_derivation_proof_type Σ _ ht p eq_refl) as hA.
  destruct (normal_derivation_proof_sound Σ _ ht p eq_refl) as [htA hiA].
  destruct (normal_derivation_proof_sound Σ _ hu q eq_refl) as [huB _].
  pose proof (normal_ctx_bridge_typing wfΣ hm huB) as huBΓ.
  assert (huA : typing Σ Γ u A).
  { eapply type_Cumul; [exact huBΓ|
      exact (deep_type_has_type Σ Γ A p sProp hA)|].
    now apply cumul_Sym. }
  assert (cProof : cumulSpec0 typing Σ Γ Conv t u A)
    by now apply cumul_PI.
  exact (conversion_along_cumul_path Γ Conv t u A T
    (typing_unique_path wfΣ Γ t A T htA hT) cProof).
Qed.

Theorem deep_normal_proof_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) p :
  DeepTypeContextComparisonAt Σ p ->
  DeepNormalContextComparisonAt Σ (nfProof p).
Proof.
  intros hp Γ Δ t u A B m nA mA s s' T hm ht hu e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof (normal_derivation_proof_type Σ _ ht p eq_refl) as hA.
  pose proof (normal_derivation_proof_type Σ _ hu m eq_refl) as hB.
  pose proof (hp Γ Δ A B m sProp sProp hm hA hB e) as cAB.
  exact (deep_normal_proof_context_retype_of_type_conv wfΣ Γ Δ t u A B
    p m nA mA s s' T hm ht hu cAB hT).
Qed.

(** The eta step across bridged contexts.  The right abstraction is typed in
    its own context and moved to the left one, where the two eta expansions are
    compared at the left product. *)
Theorem normal_whnf_lambda_context_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ Δ f g TL TR nTL nTR S S' r r' sa sb sa' sb'
      nDom nCod nBody mDom mCod mBody :
  DeepTypeContextComparisonAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepNormalContextComparisonAt Σ nBody ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nDom nCod nBody) TL nTL S ->
  deep_normal_whnf Σ Δ g (nfLambda r' sa' sb' mDom mCod mBody) TR nTR S' ->
  normal_form_eqb Σ (nfLambda r sa sb nDom nCod nBody)
    (nfLambda r' sa' sb' mDom mCod mBody) = true ->
  cumulSpec0 typing Σ Γ Conv f g TL.
Proof.
  intros hDomain hCodomain hBodyCompare hm hl hr e.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f TL nTL S
    r sa sb nDom nCod nBody hl)
    as [na [Dom [Cod [eTL [eNL [er [tf [tPi [eS
      [hDom [hCod hBodyL]]]]]]]]]]].
  destruct (deep_normal_whnf_lambda_inv Σ Δ g TR nTR S'
    r' sa' sb' mDom mCod mBody hr)
    as [na' [Dom' [Cod' [eTR [eNR [er' [tg [tPi'
      [eS' [hDom' [hCod' hBodyR]]]]]]]]]]].
  subst TL TR nTL nTR r r'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [ePi eBody].
  apply andb_true_iff in ePi as [e0 eCod].
  apply andb_true_iff in e0 as [e1 eDom].
  apply andb_true_iff in e1 as [e2 eSB].
  apply andb_true_iff in e2 as [eRel eSA].
  apply eqb_eq in eRel.
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Γ ,, vass na sa Dom) Cod nCod sb hCod)) as hwL.
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Δ ,, vass na' sa' Dom') Cod' mCod sb' hCod')) as hwR.
  pose proof (hDomain Γ Δ Dom Dom' mDom sa sa' hm hDom hDom' eDom) as cDom.
  pose proof (normal_ctx_bridge_vass wfΣ hm hwL hwR eRel cDom eSA) as hmBody.
  pose proof (hCodomain (Γ ,, vass na sa Dom) (Δ ,, vass na' sa' Dom')
    Cod Cod' mCod sb sb' hmBody hCod hCod' eCod) as cCod.
  pose proof (hBodyCompare
    (Γ ,, vass na sa Dom) (Δ ,, vass na' sa' Dom')
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na' sa' sb' (lift0 1 Dom') (lift 1 1 Cod') (lift0 1 g) (tRel 0))
    Cod Cod' mBody nCod mCod sb sb' Cod
    hmBody hBodyL hBodyR eBody
    (normal_derivation_typing Σ _ hBodyL)) as cBody.
  pose proof (normal_ctx_bridge_typing wfΣ hmBody
    (normal_derivation_typing Σ _ hBodyR)) as tActual.
  pose proof (normal_ctx_bridge_typing wfΣ hm tg) as tgΓ.
  pose proof (normal_ctx_bridge_typing wfΣ hm tPi') as tPiΓ.
  exact (normal_lambda_eta_from_components wfΣ Γ na na'
    sa sb sa' sb' Dom Dom' Cod Cod' nCod f g S S'
    tf tgΓ tPi tPiΓ hCod eRel eSA eSB eS eS' cDom cCod tActual cBody).
Qed.

Theorem deep_normal_lambda_context_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    r sa sb nDom nCod nBody :
  DeepTypeContextComparisonAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepNormalContextComparisonAt Σ nBody ->
  DeepNormalContextComparisonAt Σ (nfLambda r sa sb nDom nCod nBody).
Proof.
  intros hDomain hCodomain hBodyCompare
    Γ Δ f g A B m nA mA S S' T hm hf hg e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  destruct (deep_normal_lambda_reduction_certificate Σ Γ f A nA S
    r sa sb nDom nCod nBody hf) as [f' [TL [hrF hF]]].
  destruct (deep_normal_lambda_reduction_certificate Σ Δ g B mA S'
    r0 domain_sort codomain_sort m1 m2 m3 hg) as [g' [TR [hrG hG]]].
  pose proof (normal_whnf_lambda_context_comparison_step wfΣ Γ Δ f' g'
    TL TR nA mA S S' r r0 sa sb domain_sort codomain_sort
    nDom nCod nBody m1 m2 m3
    hDomain hCodomain hBodyCompare hm hF hG e) as cMid.
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ f g f' g'
    TL TR T S S' hm hrF hrG cMid hT).
Qed.

(** A projection node compared across bridged contexts.  The parameters and
    the scrutinee are compared by their own soundness, the congruence rule
    settles those two, and the instance and field sort recorded on the node are
    then transported by the alpha rule, for which the right projection has to
    be retyped at the left field type. *)
Theorem deep_neutral_proj_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) p u nparams sp nc :
  args_comparison_sound Σ nparams ->
  DeepNeutralContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ (nfProj p (normal_instance u) nparams sp nc).
Proof.
  intros hpar hscrut Γ Δ t w A B s s' m hm ht hw e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  pose proof e as eCopy.
  apply andb_true_iff in eCopy as [e0 eScrut].
  apply andb_true_iff in e0 as [e1 eSort].
  apply andb_true_iff in e1 as [e2 eParams].
  apply andb_true_iff in e2 as [eProj eInst].
  apply eqb_eq in eProj. subst projection.
  destruct (normal_instance_eqb_shape Σ u _ eInst) as [v ->].
  destruct (normal_derivation_neutral_proj_inv ht) as
    [u0 [params [c [md [id [cd [pd [sr [nI [nfield
      [-> [eu0 [hd [hlen [hI [hargs [hc [hfield hsort]]]]]]]]]]]]]]]]]].
  apply normal_instance_injective in eu0. subst u0.
  destruct (normal_derivation_neutral_proj_inv hw) as
    [v0 [params' [c' [md' [id' [cd' [pd' [sr' [nI' [nfield'
      [-> [ev0 [hd' [hlen' [hI' [hargs' [hc' [hfield' hsort']]]]]]]]]]]]]]]]]].
  apply normal_instance_injective in ev0. subst v0.
  destruct (annotated_projection_unique hd hd') as [-> [-> [-> ->]]].
  pose proof (hscrut Γ Δ c c' (tInd (proj_ind p) u params)
    (tInd (proj_ind p) v params') sr sr' m3 hm hc hc' eScrut) as cScrut.
  pose proof (normal_derivation_typing Σ _ hc) as htc.
  pose proof (normal_derivation_typing Σ _ hargs) as hiL.
  pose proof (deep_args_sound_pairwise Σ Γ Δ params params' _ _ nparams m2
    hargs hargs' eParams hpar) as hpairs.
  pose proof (cumul_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ params params'
    _ hm hiL hpairs) as hTyped.
  cbn [normalization_typing] in htc, hiL.
  pose proof (ept_cstr_telescope (typing_wf_local htc) (proj1 hd)
    (annotated_scrutinee_instance (proj1 (proj1 hd)) htc)) as hwpars.
  assert (hwP : wf_local Σ (Γ ,,, subst_instance u md'.(ind_params))).
  { unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    exact (All_local_env_app_inv hwpars).1. }
  destruct (cumul_ctx_inst_subslet hwP hTyped)
    as [hiR [ss [ss' [hcs [hcs' hsub2]]]]].
  pose proof (@cumul_ctx_inst_impl _ (fun Δ0 t0 u0 A0 =>
    cumulSpec0 typing Σ Δ0 Conv t0 u0 A0) Γ Γ params params' _ hTyped
    (fun t0 u0 A0 h => h.1)) as hConvArgs.
  pose proof (projection_scrutinee_right hd hiR hConvArgs htc
    (cumul_typing wfΣ _ _ _ _ _ cScrut).2) as htcu'.
  pose proof (deep_type_has_type Σ _ _ _ _ hfield) as hA0sort.
  assert (cStep : cumulSpec0 typing Σ Γ Conv
    (tProj p u params sp c) (tProj p u params' sp c')
    (subst0 (c :: List.rev params) (proj_type pd')@[u])).
  { eapply cumul_Proj; [exact hd|exact hlen|exact hA0sort|exact hConvArgs|
      exact cScrut|exact hsort]. }
  pose proof (declared_projection_sorting hd htcu' hlen' hiR) as hM0su.
  assert (hM0sp : typing Σ Γ
    (subst0 (c' :: List.rev params') (proj_type pd')@[u]) (tSort sp)).
  { eapply (typing_retype_sort_eqb wfΣ);
      [exact (typing_wf_sort wfΣ hA0sort)| |exact hM0su].
    apply normal_sort_eqb_spec. now symmetry. }
  assert (htMid : typing Σ Γ (tProj p u params' sp c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])).
  { eapply type_Proj; [exact hd|exact htcu'|exact hlen'|exact hiR|
      exact hM0sp|exact hsort]. }
  pose proof (normal_ctx_bridge_typing wfΣ hm
    (deep_type_has_type Σ _ _ _ _ hfield')) as hB0sort.
  assert (hsu : eq_sort Σ (subst_instance_sort u (proj_sort pd')) field_sort).
  { etransitivity;
      [exact (compare_sort_instances_agree (proj_sort pd')
        (proj1 (normal_instance_eqb_spec Σ u v) eInst))|exact hsort']. }
  pose proof (normal_projection_field_instance_conv wfΣ Γ pd' u v c' params'
    (subst_instance_sort u (proj_sort pd')) field_sort
    (proj1 (normal_instance_eqb_spec Σ u v) eInst) hM0su hB0sort hsu) as cMB.
  assert (htwΔ : typing Σ Δ (tProj p v params' field_sort c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[v])).
  { eapply type_Proj;
      [exact hd|exact (normal_derivation_typing Σ _ hc')|exact hlen'|
       exact (normal_derivation_typing Σ _ hargs')|
       exact (deep_type_has_type Σ _ _ _ _ hfield')|exact hsort']. }
  assert (htw : typing Σ Γ (tProj p v params' field_sort c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])).
  { eapply type_Cumul;
      [exact (normal_ctx_bridge_typing wfΣ hm htwΔ)|exact hM0su|].
    now apply cumul_Sym. }
  pose proof (cumul_typing wfΣ _ _ _ _ _ cStep) as [htA0 htMidA0].
  pose proof (typing_unique_path wfΣ Γ (tProj p u params' sp c')
    (subst0 (c' :: List.rev params') (proj_type pd')@[u])
    (subst0 (c :: List.rev params) (proj_type pd')@[u])
    htMid htMidA0) as hpath.
  pose proof (typing_along_cumul_path Γ (tProj p v params' field_sort c')
    _ _ hpath htw) as htwA0.
  pose proof (normal_projection_annotation_alpha Γ p u v params'
    sp field_sort c' (subst0 (c :: List.rev params) (proj_type pd')@[u])
    htMidA0 htwA0 eInst eSort) as cAlpha.
  pose proof (cumul_Trans typing Σ Γ Conv
    (tProj p u params sp c) (tProj p u params' sp c')
    (tProj p v params' field_sort c')
    (subst0 (c :: List.rev params) (proj_type pd')@[u])
    (typing_closed_context htA0) cStep cAlpha) as cFull.
  exact (conversion_along_cumul_path Γ Conv
    (tProj p u params sp c) (tProj p v params' field_sort c') _ A
    (typing_unique_path wfΣ Γ (tProj p u params sp c) _ A htA0
      (normal_derivation_typing Σ _ ht)) cFull).
Qed.

(** Inversion for a context walk: the shape of the context determines the
    shape of its normal form and exposes the derivations of the components. *)
Definition normal_context_inv_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_context Γ Δ n =>
      (Δ = [] -> n = nfNil) ×
      (forall na s A Θ, Δ = vass na s A :: Θ ->
        ∑ nA nΘ,
          n = nfCons (nfAssum na.(binder_relevance) s nA) nΘ ×
          deep_context Σ Γ Θ nΘ ×
          deep_type Σ (Γ ,,, Θ) A nA s) ×
      (forall na s b A Θ, Δ = vdef na s b A :: Θ ->
        ∑ nA nb nΘ,
          n = nfCons (nfDef na.(binder_relevance) s nA nb) nΘ ×
          deep_context Σ Γ Θ nΘ ×
          deep_type Σ (Γ ,,, Θ) A nA s ×
          deep_normal Σ (Γ ,,, Θ) b nb A nA s)
  | _ => unit
  end.

Lemma normal_derivation_context_inv {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_context_inv_property Σ j.
Proof.
  induction h; cbn [normal_context_inv_property] in *; try exact tt.
  - split; [reflexivity|].
    split; intros; discriminate.
  - split; [intro eq; discriminate eq|].
    split.
    + intros na0 s0 A0 Θ eq. injection eq as <- <- <- <-.
      exists nA, nΔ. exact (eq_refl, (h1, h2)).
    + intros; discriminate.
  - split; [intro eq; discriminate eq|].
    split.
    + intros; discriminate.
    + intros na0 s0 b0 A0 Θ eq. injection eq as <- <- <- <- <-.
      exists nA, nb, nΔ. exact (eq_refl, (h1, (h2, h3))).
Qed.

(** A context whose declarations compare: each type by its own comparison,
    each let body by the comparison of its normal form. *)
Fixpoint context_comparison_sound {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfAssum _ _ nA) tail =>
      DeepTypeContextComparisonAt Σ nA × context_comparison_sound Σ tail
  | nfCons (nfDef _ _ nA nb) tail =>
      DeepTypeContextComparisonAt Σ nA ×
      DeepNormalContextComparisonAt Σ nb ×
      context_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Two contexts whose normal forms agree extend the bridge.  This is what
    lets a comparison go under the binders a case or a fixed point opens. *)
Theorem deep_context_bridge_ext {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Ξ0 Θ :
  forall Θ' nΘ nΘ',
  normal_ctx_move Σ Γ Ξ0 -> normal_ctx_data_eq Δ Ξ0 -> wf_local Σ Ξ0 ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ nΘ ->
  deep_context Σ Δ Θ' nΘ' ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  context_comparison_sound Σ nΘ ->
  ∑ Ξ, normal_ctx_move Σ (Γ ,,, Θ) (Ξ0 ,,, Ξ) ×
       normal_ctx_data_eq Θ' Ξ × wf_local Σ (Ξ0 ,,, Ξ).
Proof.
  induction Θ as [|d Θ ih];
    intros Θ' nΘ nΘ' hm0 he0 hw0 hwL hwR hL hR e hsound.
  - pose proof ((normal_derivation_context_inv Σ _ hL).1 eq_refl) as ->.
    destruct Θ' as [|d' Θ'].
    + exact (existT _ ([] : context) (hm0, (normal_ctx_data_eq_refl, hw0))).
    + destruct d' as [na' [b'|] A' s'].
      * destruct ((normal_derivation_context_inv Σ _ hR).2.2 na' s' b' A' Θ'
          eq_refl) as [nA' [nb' [nΘ0 [-> _]]]].
        discriminate e.
      * destruct ((normal_derivation_context_inv Σ _ hR).2.1 na' s' A' Θ'
          eq_refl) as [nA' [nΘ0 [-> _]]].
        discriminate e.
  - destruct d as [na [b|] A sd].
    + destruct ((normal_derivation_context_inv Σ _ hL).2.2 na sd b A Θ eq_refl)
        as [nA [nb [nΘ0 [-> [hΘ [hA hb]]]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_context_inv Σ _ hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.2
             na' sd' b' A' Θ' eq_refl)
             as [nA' [nb' [nΘ0' [-> [hΘ' [hA' hb']]]]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eBody].
           apply andb_true_iff in e1 as [e2 eType].
           apply andb_true_iff in e2 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [context_comparison_sound] in hsound.
           destruct hsound as [hTA [hNb hrest]].
           pose proof (All_local_env_tip hwL).1 as hwLΘ.
           pose proof (All_local_env_tip hwR).1 as hwRΘ.
           destruct (ih Θ' nΘ0 nΘ0' hm0 he0 hw0 hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app;
                 [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' eType) as cA.
           pose proof (hNb (Γ ,,, Θ) (Δ ,,, Θ') b b' A A' nb' nA nA' sd sd' A
             hmΘ hb hb' eBody (normal_derivation_typing Σ _ hb)) as cb.
           destruct (normal_ctx_bridge_vdef_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA cb eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vdef na' sd b' A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> _]]].
           discriminate e.
    + destruct ((normal_derivation_context_inv Σ _ hL).2.1 na sd A Θ eq_refl)
        as [nA [nΘ0 [-> [hΘ hA]]]].
      destruct Θ' as [|d' Θ'].
      * pose proof ((normal_derivation_context_inv Σ _ hR).1 eq_refl) as ->.
        discriminate e.
      * destruct d' as [na' [b'|] A' sd'].
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.2
             na' sd' b' A' Θ' eq_refl) as [nA' [nb' [nΘ0' [-> _]]]].
           discriminate e.
        -- destruct ((normal_derivation_context_inv Σ _ hR).2.1
             na' sd' A' Θ' eq_refl) as [nA' [nΘ0' [-> [hΘ' hA']]]].
           cbn [normal_form_eqb] in e.
           apply andb_true_iff in e as [e0 eTail].
           apply andb_true_iff in e0 as [e1 eType].
           apply andb_true_iff in e1 as [eRel eSort].
           apply eqb_eq in eRel.
           cbn [context_comparison_sound] in hsound.
           destruct hsound as [hTA hrest].
           pose proof (All_local_env_tip hwL).1 as hwLΘ.
           pose proof (All_local_env_tip hwR).1 as hwRΘ.
           destruct (ih Θ' nΘ0 nΘ0' hm0 he0 hw0 hwLΘ hwRΘ hΘ hΘ' eTail hrest)
             as [Ξ [hmΞ [heΞ hwΞ]]].
           assert (heF : normal_ctx_data_eq (Δ ,,, Θ') (Ξ0 ,,, Ξ))
             by (unfold app_context; apply All2_app;
                 [exact heΞ|exact he0]).
           assert (hmΘ : normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ'))
             by (exists (Ξ0 ,,, Ξ); exact (hmΞ, (heF, hwΞ))).
           pose proof (hTA (Γ ,,, Θ) (Δ ,,, Θ') A A' nA' sd sd'
             hmΘ hA hA' eType) as cA.
           destruct (normal_ctx_bridge_vass_at wfΣ hmΞ heF hwΞ hwL hwR eRel
             cA eSort) as [hmStep [_ hwStep]].
           refine (existT _ (Ξ ,, vass na' sd A') (hmStep, (_, hwStep))).
           apply normal_ctx_data_eq_snoc; [exact heΞ|reflexivity|reflexivity].
Qed.

Theorem deep_context_bridge {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Θ :
  forall Θ' nΘ nΘ',
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ') ->
  deep_context Σ Γ Θ nΘ ->
  deep_context Σ Δ Θ' nΘ' ->
  normal_form_eqb Σ nΘ nΘ' = true ->
  context_comparison_sound Σ nΘ ->
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ').
Proof.
  intros Θ' nΘ nΘ' [Ξ0 [hm0 [he0 hw0]]] hwL hwR hL hR e hsound.
  destruct (deep_context_bridge_ext wfΣ Γ Δ Ξ0 Θ Θ' nΘ nΘ'
    hm0 he0 hw0 hwL hwR hL hR e hsound) as [Ξ [hmΞ [heΞ hwΞ]]].
  exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
  unfold app_context. apply All2_app; [exact heΞ|exact he0].
Qed.

(** The branch types the walk visits, in the order it visits them. *)
Fixpoint case_branch_types ci md id p ptm (k : nat)
    (ctors : list constructor_body) (brs : list (branch term)) : list term :=
  match ctors, brs with
  | cdecl :: ctors', br :: brs' =>
      (case_branch_type ci.(ci_ind) md id p br ptm k cdecl).2
        :: case_branch_types ci md id p ptm (S k) ctors' brs'
  | _, _ => []
  end.

(** Inversion for a branch walk, keyed on the constructors it walks. *)
Definition normal_branches_inv_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_branches Γ ci md id p k ctors brs n =>
      (ctors = [] -> brs = [] × n = nfNil) ×
      (forall cdecl ctors', ctors = cdecl :: ctors' ->
        ∑ br brs' s nctx nty nb nbs,
          brs = br :: brs' ×
          n = nfCons (nfBranch nctx nty nb) nbs ×
          deep_context Σ Γ
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1 nctx ×
          deep_type Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s ×
          deep_normal Σ (Γ ,,,
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).1)
            br.(bbody) nb
            (case_branch_type ci.(ci_ind) md id p br
              (case_predicate_term ci md id p) k cdecl).2 nty s ×
          deep_branches Σ Γ ci md id p (S k) ctors' brs' nbs)
  | _ => unit
  end.

Lemma normal_derivation_branches_inv {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_branches_inv_property Σ j.
Proof.
  induction h; cbn [normal_branches_inv_property] in *; try exact tt.
  - split; [intros _; exact (eq_refl, eq_refl)|intros; discriminate].
  - split; [intro eq; discriminate eq|].
    intros cdecl0 ctors0 eq. injection eq as <- <-.
    exists br, brs, s, nctx, nty, nb, nbs.
    exact (eq_refl, (eq_refl, (h1, (h2, (h3, h4))))).
Qed.

(** Branches whose components compare: the context of each branch and its
    body. *)
Fixpoint branches_comparison_sound {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfBranch nctx _ nb) tail =>
      context_comparison_sound Σ nctx ×
      DeepNormalContextComparisonAt Σ nb ×
      branches_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Two branch walks whose normal forms agree compare branch by branch.  Each
    body is compared under the bridge its own branch context opens, and the
    stored contexts are the declared one up to names on both sides, which is
    what the congruence compares them by. *)
Theorem deep_branches_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ ci md id p p' :
  forall ctors k brs brs' nbs nbs',
  normal_ctx_bridge Σ Γ Δ ->
  deep_branches Σ Γ ci md id p k ctors brs nbs ->
  deep_branches Σ Δ ci md id p' k ctors brs' nbs' ->
  normal_form_eqb Σ nbs nbs' = true ->
  branches_comparison_sound Σ nbs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs ->
  All2 (fun cdecl br =>
    eq_context_upto_names br.(bcontext)
      (cstr_branch_context ci.(ci_ind) md cdecl)) ctors brs' ->
  cumul_branches (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    Γ p brs brs'
    (case_branch_types ci md id p (case_predicate_term ci md id p) k ctors brs).
Proof.
  induction ctors as [|cdecl ctors ih];
    intros k brs brs' nbs nbs' hm hL hR e hsound halphaL halphaR.
  - destruct ((normal_derivation_branches_inv Σ _ hL).1 eq_refl) as [-> ->].
    destruct ((normal_derivation_branches_inv Σ _ hR).1 eq_refl) as [-> _].
    constructor.
  - destruct ((normal_derivation_branches_inv Σ _ hL).2 cdecl ctors eq_refl)
      as [br [brs0 [s [nctx [nty [nb [nbs0
        [-> [-> [hctx [hty [hbody hrest]]]]]]]]]]]].
    destruct ((normal_derivation_branches_inv Σ _ hR).2 cdecl ctors eq_refl)
      as [br' [brs0' [s' [nctx' [nty' [nb' [nbs0'
        [-> [-> [hctx' [hty' [hbody' hrest']]]]]]]]]]]].
    cbn [normal_form_eqb] in e.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eBody].
    apply andb_true_iff in e1 as [eCtx eType].
    cbn [branches_comparison_sound] in hsound.
    destruct hsound as [hCtxSound [hBodySound hrestSound]].
    depelim halphaL. depelim halphaR.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hty)) as hwL.
    pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ hty')) as hwR.
    pose proof (deep_context_bridge wfΣ Γ Δ _ _ nctx nctx'
      hm hwL hwR hctx hctx' eCtx hCtxSound) as hmBody.
    pose proof (hBodySound _ _ (bbody br) (bbody br') _ _ nb' nty nty' s s'
      _ hmBody hbody hbody' eBody
      (normal_derivation_typing Σ _ hbody)) as cBody.
    cbn [case_branch_types]. constructor.
    + split.
      * transitivity (cstr_branch_context ci md cdecl); [exact a|now symmetry].
      * rw case_branch_type_fst (case_branch_context_eq a) in cBody.
        exact cBody.
    + exact (ih (S k) brs0 brs0' nbs0 nbs0' hm hrest hrest' eTail hrestSound
        halphaL halphaR).
Qed.

(** ** Re-annotating the sorts of a context

    A declaration comparison is indexed by ONE sort, which both declarations
    must record, so two contexts at equal universe instances are comparable
    only after the right one is given the left one's sort annotations.  This
    is the device [normal_ctx_move] already uses.  Nothing that a walk reads
    sees the annotations, so they are put back at the end. *)
Definition subst_instance_at (u v : Instance.t) (X : context) : context :=
  map (fun d =>
    {| decl_name := d.(decl_name);
       decl_body := option_map (subst_instance v) d.(decl_body);
       decl_type := subst_instance v d.(decl_type);
       decl_sort := subst_instance_sort u d.(decl_sort) |}) X.

Definition ctx_sorts_eq (Δ Δ' : context) : Type :=
  All2 (fun d d' => d.(decl_name) = d'.(decl_name) ×
    d.(decl_body) = d'.(decl_body) × d.(decl_type) = d'.(decl_type)) Δ Δ'.

Lemma ctx_sorts_eq_at u v X :
  ctx_sorts_eq (subst_instance_at u v X) (subst_instance v X).
Proof.
  induction X as [|d X ih]; [constructor|].
  constructor; [|exact ih].
  destruct d as [na [b|] T sd]; cbn; repeat split; reflexivity.
Qed.

(** A typing derivation reads the names, the bodies and the types of a
    context, and never a sort annotation: [urenaming] is the witness, since it
    compares exactly those three fields.  So the identity renaming carries a
    derivation from a context to one that differs only in its annotations. *)
Lemma urenaming_sorts_eq (P : nat -> bool) {Δ Δ' : context} :
  ctx_sorts_eq Δ Δ' -> urenaming P Δ Δ' ren_id.
Proof.
  intros h i decl _ hnth.
  destruct (All2_nth_error_Some _ _ h hnth) as [decl' [hnth' [en [eb et]]]].
  exists decl'. split; [exact hnth'|].
  unfold ren_id. repeat split.
  - rw en. apply eq_binder_annot_refl.
  - rw et. now apply rename_ext.
  - destruct decl as [na [b|] T sd]; cbn in eb |- *; [|exact I].
    rw -eb. cbn. now f_equal.
Qed.

Lemma typing_sorts_eq {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Δ Δ' t T} :
  ctx_sorts_eq Δ Δ' -> wf_local Σ Δ' -> typing Σ Δ t T -> typing Σ Δ' t T.
Proof.
  intros he hw ht.
  pose proof (h := typing_rename (Σ := Σ) (f := ren_id) hw
    (urenaming_sorts_eq _ he) ht).
  assert (e : forall x, rename ren_id x = x) by (intro x; apply rename_ren_id).
  now rw !e in h.
Qed.

(** The re-annotated context is well formed.  Its types are those of the right
    instance, so a derivation moves there by the transfer above; its
    annotations are those of the left, and the two instances being equal, the
    two sorts are convertible, so the recorded one types the same type. *)
Lemma wf_local_subst_instance_at {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ u v Θ :
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  wf_local Σ (Γ ,,, subst_instance u Θ) ->
  wf_local Σ (Γ ,,, subst_instance v Θ) ->
  wf_local Σ (Γ ,,, subst_instance_at u v Θ).
Proof.
  intro hi.
  induction Θ as [|d Θ ih]; intros hu hv; [exact hv|].
  cbn in hu, hv |- *.
  apply All_local_env_tip in hu as [hwu hdu].
  apply All_local_env_tip in hv as [hwv hdv].
  pose proof (hw := ih hwu hwv).
  apply All_local_env_snoc; [exact hw|].
  assert (hcs : ctx_sorts_eq (Γ ,,, subst_instance v Θ)
    (Γ ,,, subst_instance_at u v Θ)).
  { unfold app_context. apply All2_app.
    - clear. induction Θ as [|d Θ ih]; [constructor|].
      constructor; [|exact ih].
      destruct d as [na' [b'|] T' sd']; cbn; repeat split; reflexivity.
    - clear. induction Γ as [|d Γ ih]; [constructor|].
      constructor; [|exact ih]. repeat split; reflexivity. }
  destruct hdu as [hbu [su [hTu [esu hrelu]]]].
  destruct hdv as [hb [s [hT [es hrel]]]].
  cbn in hTu, esu, hrelu, hT, es, hrel.
  rw -esu in hTu. rw -es in hT. rw -es in hrel.
  destruct d as [na [b|] T sd]; cbn in hb, hTu, hT, hrel |- *.
  all: assert (ecmp : compare_sort Σ Conv sd@[v] sd@[u])
    by (symmetry; exact (compare_sort_instances_agree sd hi)).
  all: pose proof (hT' := typing_sorts_eq wfΣ hcs hw hT);
       pose proof (wsu := typing_wf_sort wfΣ hTu);
       pose proof (wfΔ := typing_wf_local hT');
       assert (hTat : typing Σ (Γ ,,, subst_instance_at u v Θ) T@[v]
         (tSort sd@[u]))
         by (eapply type_Cumul;
               [exact hT'|apply type_Sort; [exact wfΔ|exact wsu]|
                apply cumul_Sort;
                  [exact wfΔ|exact (typing_wf_sort wfΣ hT')|exact wsu|
                   exact ecmp]]).
  - split; [exact (typing_sorts_eq wfΣ hcs hw hb)|].
    exists sd@[u]. split; [exact hTat|].
    split; [reflexivity|destruct sd; cbn in hrel |- *; exact hrel].
  - split; [exact tt|].
    exists sd@[u]. split; [exact hTat|].
    split; [reflexivity|destruct sd; cbn in hrel |- *; exact hrel].
Qed.

Lemma ctx_sorts_eq_subst_telescope ss k Ξ Ξ' :
  ctx_sorts_eq Ξ Ξ' ->
  ctx_sorts_eq (subst_telescope ss k Ξ) (subst_telescope ss k Ξ').
Proof.
  intro h. unfold subst_telescope, mapi.
  generalize 0 as n. induction h as [|d d' Ξ Ξ' hd h ih]; intro n;
    [constructor|].
  cbn. constructor; [|exact (ih (S n))].
  destruct hd as [en [eb et]].
  destruct d as [na [b|] T sd]; destruct d' as [na' [b'|] T' sd'];
    cbn in en, eb, et; try discriminate eb; cbn;
    repeat split; congruence.
Qed.

Lemma ctx_inst_sorts_eq {cf : checker_flags} {Σ : global_env_ext} Γ args Ξ Ξ' :
  ctx_sorts_eq Ξ Ξ' ->
  ctx_inst (typing Σ) Γ args Ξ -> ctx_inst (typing Σ) Γ args Ξ'.
Proof.
  intros he h. induction h in Ξ', he |- *.
  - depelim he. constructor.
  - depelim he. destruct y as [na' [b'|] T' sd']; destruct p as [en [eb et]];
      cbn in eb, et; try discriminate eb.
    subst T'. constructor; [assumption|].
    exact (IHh _ (ctx_sorts_eq_subst_telescope _ _ _ _ he)).
  - depelim he. destruct y as [na' [b'|] T' sd']; destruct p as [en [eb et]];
      cbn in eb, et; try discriminate eb.
    injection eb as <-. subst T'. constructor.
    exact (IHh _ (ctx_sorts_eq_subst_telescope _ _ _ _ he)).
Qed.

Lemma context_subst_sorts_eq Ξ Ξ' args ss :
  ctx_sorts_eq Ξ Ξ' ->
  context_subst Ξ args ss -> context_subst Ξ' args ss.
Proof.
  intros he h. induction h in Ξ', he |- *.
  - depelim he. constructor.
  - depelim he. destruct y as [na' [b'|] T' sd']; destruct p as [en [eb et]];
      cbn in eb, et; try discriminate eb.
    constructor. exact (IHh _ he).
  - depelim he. destruct y as [na' [b'|] T' sd']; destruct p as [en [eb et]];
      cbn in eb, et; try discriminate eb.
    injection eb as <-. constructor. exact (IHh _ he).
Qed.

(** A substitution relation does not read the right context's names or sorts
    either: its declarations carry them as separate fields. *)
Lemma ctx_sorts_eq_data_eq {Δ Δ'} :
  ctx_sorts_eq Δ Δ' -> normal_ctx_data_eq Δ Δ'.
Proof.
  intro h. eapply All2_impl; [exact h|].
  now intros d d' [en [eb et]].
Qed.

Lemma conv_subslet2_retype_right {cf : checker_flags}
    {Σ : global_env_ext} {Γ ss ss'} {Ξ0 Ξ1 Ξ1' : context} :
  normal_ctx_data_eq Ξ1 Ξ1' ->
  conv_subslet2 (Σ := Σ) Γ ss ss' Ξ0 Ξ1 ->
  conv_subslet2 (Σ := Σ) Γ ss ss' Ξ0 Ξ1'.
Proof.
  intros he h. induction h in Ξ1', he |- *.
  - depelim he. constructor.
  - depelim he. destruct y as [na1 [b1|] T1 sd1]; destruct p as [et eb];
      cbn in eb, et; try discriminate eb.
    subst T1. constructor; [exact (IHh _ he)|assumption|assumption|assumption].
  - depelim he. destruct y as [na1 [b1|] T1 sd1]; destruct p as [et eb];
      cbn in eb, et; try discriminate eb.
    injection eb as <-. subst T1.
    constructor; [exact (IHh _ he)|assumption|assumption|assumption].
Qed.

Lemma normal_instance_conv {cf : checker_flags}
    {Σ : global_env_ext} Γ (X A : term) {u v} :
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  typing Σ Γ X@[u] A -> typing Σ Γ X@[v] A ->
  cumulSpec0 typing Σ Γ Conv X@[u] X@[v] A.
Proof.
  intros hi hl hr.
  eapply cumul_Alpha; [exact hl|exact hr|].
  now apply eq_term_univ_instances.
Qed.

(** ** Two instantiations of one telescope

    The spine of a case is walked twice, once at each side's universe
    instance, and the two walks must be related as substitutions.  At an
    assumption the argument comparison supplies everything the relation asks
    for, so nothing about the two telescopes is needed beyond their being
    instantiations of one; a let would additionally need its two bodies
    compared, which is the remaining generalisation. *)
Lemma conv_subslet2_instances_aux {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ (tel : context) :
  forall u v s s' Δ Δ' pars pars' args args',
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  wf_local Σ (Γ ,,, Δ ,,, List.rev (subst_instance u tel)) ->
  wf_local Σ (Γ ,,, Δ' ,,, List.rev (subst_instance_at u v tel)) ->
  cumul_ctx Σ (Γ ,,, Δ') (Γ ,,, Δ) ->
  conv_subslet2 (Σ := Σ) Γ s s' Δ Δ' ->
  context_subst Δ pars s -> context_subst Δ' pars' s' ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (subst_telescope s 0 (subst_instance u tel)) ->
  ctx_inst (typing Σ) Γ args'
    (subst_telescope s' 0 (subst_instance_at u v tel)) ->
  ∑ ss ss',
    context_subst (Δ ,,, List.rev (subst_instance u tel)) (pars ++ args) ss ×
    context_subst (Δ' ,,, List.rev (subst_instance_at u v tel))
      (pars' ++ args') ss' ×
    conv_subslet2 (Σ := Σ) Γ ss ss'
      (Δ ,,, List.rev (subst_instance u tel))
      (Δ' ,,, List.rev (subst_instance_at u v tel)).
Proof.
  induction tel as [|[na [b|] T sd] tel ih];
    intros u v s s' Δ Δ' pars pars' args args' hi hwL hwR hcc hsub hp hp' hc hr.
  - cbn in hc, hr. depelim hc. depelim hr. cbn. rw !app_nil_r.
    exists s, s'. exact (hp, (hp', hsub)).
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    rw subst_telescope_cons in hr. cbn in hr. depelim hr.
    cbn in hwL, hwR. rw /app_context -app_assoc in hwL, hwR.
    assert (hwheadL : wf_local Σ (Γ ,,, Δ ,,
      vdef na (subst_instance_sort u sd) b@[u] T@[u])).
    { exact (All_local_env_app_inv hwL).1. }
    assert (hwheadR : wf_local Σ (Γ ,,, Δ' ,,
      vdef na (subst_instance_sort u sd) b@[v] T@[v])).
    { rw -!app_assoc in hwR. exact (All_local_env_app_inv hwR).1. }
    destruct (All_local_env_tip hwheadL) as [hwΔ hjL].
    destruct (All_local_env_tip hwheadR) as [hwΔ' hjR].
    pose proof (hbL := unlift_TermTyp hjL).
    pose proof (hbR := unlift_TermTyp hjR).
    destruct hjL as [_ [sL [hTL [esL hrL]]]].
    destruct hjR as [_ [sR [hTR [esR hrR]]]].
    cbn in esL, esR. subst sL sR. cbn in hTL, hTR, hbL, hbR.
    pose proof (hwΓ := (All_local_env_app_inv hwΔ).1).
    pose proof (hsL := PCUICSubstitution.substitution (Δ := [])
      (conv_subslet2_left hsub) hbL).
    pose proof (hsR := PCUICSubstitution.substitution (Δ := [])
      (conv_subslet2_right hsub) hbR).
    pose proof (cT1 := typing_subst_congr_list2 hwΓ hwΔ' hcc hsub hTL).
    pose proof (hTRs' := PCUICSubstitution.substitution (Δ := [])
      (conv_subslet2_right hsub) hTR).
    cbn in cT1, hTRs', hsL, hsR.
    pose proof (cT2 := subst_instance_conv s' T
      (tSort (subst_instance_sort u sd)) hi
      (cumul_typing wfΣ _ _ _ _ _ cT1).2 hTRs').
    pose proof (cT := cumul_Trans typing Σ Γ Conv _ _ _ _
      (typing_closed_context hTRs') cT1 cT2).
    pose proof (cb1 := typing_subst_congr_list2 hwΓ hwΔ' hcc hsub hbL).
    assert (hbRs : typing Σ Γ (subst0 s' b@[v]) (subst0 s T@[u])).
    { eapply type_Cumul;
        [exact hsR|exact (cumul_typing wfΣ _ _ _ _ _ cT).1|now apply cumul_Sym]. }
    pose proof (cb2 := subst_instance_conv s' b (subst0 s T@[u]) hi
      (cumul_typing wfΣ _ _ _ _ _ cb1).2 hbRs).
    pose proof (cb := cumul_Trans typing Σ Γ Conv _ _ _ _
      (typing_closed_context hsL) cb1 cb2).
    cbn in hsL, hsR.
    assert (hsub' : conv_subslet2 (Σ := Σ) Γ
      (subst0 s b@[u] :: s) (subst0 s' b@[v] :: s')
      (Δ ,, vdef na (subst_instance_sort u sd) b@[u] T@[u])
      (Δ' ,, vdef na (subst_instance_sort u sd) b@[v] T@[v])).
    { econstructor; eassumption. }
    pose proof (hTLc := context_cumulativity_typing hcc hwΔ' hTL).
    pose proof (hbLc := context_cumulativity_typing hcc hwΔ' hbL).
    pose proof (cTd := normal_instance_conv (Γ ,,, Δ') T
      (tSort (subst_instance_sort u sd)) hi hTLc hTR).
    assert (hbLc' : typing Σ (Γ ,,, Δ') b@[u] T@[v]).
    { eapply type_Cumul; [exact hbLc|exact hTR|exact cTd]. }
    pose proof (cbd := normal_instance_conv (Γ ,,, Δ') b T@[v] hi hbLc' hbR).
    assert (hcc' : cumul_ctx Σ
      (Γ ,,, (Δ' ,, vdef na (subst_instance_sort u sd) b@[v] T@[v]))
      (Γ ,,, (Δ ,, vdef na (subst_instance_sort u sd) b@[u] T@[u]))).
    { constructor; [exact hcc|].
      eapply all_decls_alpha_vdef; [reflexivity| |].
      - split; [now apply cumul_Sym|exact hbLc'].
      - split; [|exact hTLc].
        eapply cumulSpec0_change_pb. now apply cumul_Sym. }
    rw -(subst_app_telescope [subst0 s b@[u]] s 0) in hc.
    rw -(subst_app_telescope [subst0 s' b@[v]] s' 0) in hr.
    rw -!app_assoc in hwR.
    specialize (ih u v (subst0 s b@[u] :: s) (subst0 s' b@[v] :: s')
      (Δ ,, vdef na (subst_instance_sort u sd) b@[u] T@[u])
      (Δ' ,, vdef na (subst_instance_sort u sd) b@[v] T@[v])
      pars pars' args args' hi hwL hwR hcc' hsub'
      ltac:(constructor; exact hp) ltac:(constructor; exact hp') hc hr).
    destruct ih as [ss [ss' [hcs [hcs' hss]]]].
    exists ss, ss'. cbn.
    rw /app_context -!app_assoc. exact (hcs, (hcs', hss)).
  - rw subst_telescope_cons in hc. cbn in hc. depelim hc.
    rw subst_telescope_cons in hr. cbn in hr. depelim hr.
    cbn in hwL, hwR. rw /app_context -!app_assoc in hwL, hwR.
    assert (hwheadL : wf_local Σ (Γ ,,, Δ ,,
      vass na (subst_instance_sort u sd) T@[u])).
    { exact (All_local_env_app_inv hwL).1. }
    assert (hwheadR : wf_local Σ (Γ ,,, Δ' ,,
      vass na (subst_instance_sort u sd) T@[v])).
    { exact (All_local_env_app_inv hwR).1. }
    destruct (All_local_env_tip hwheadL) as [hwΔ hjL].
    destruct (All_local_env_tip hwheadR) as [hwΔ' hjR].
    destruct hjL as [_ [sL [hTL [esL hrL]]]].
    destruct hjR as [_ [sR [hTR [esR hrR]]]].
    cbn in esL, esR. subst sL sR. cbn in hTL, hTR.
    destruct t0 as [ca [ha ha']].
    cbn in ca, ha, ha', t1.
    assert (hsub' : conv_subslet2 (Σ := Σ) Γ (i :: s) (i' :: s')
      (Δ ,, vass na (subst_instance_sort u sd) T@[u])
      (Δ' ,, vass na (subst_instance_sort u sd) T@[v])).
    { econstructor; eassumption. }
    pose proof (hTLc := context_cumulativity_typing hcc hwΔ' hTL).
    pose proof (cTd := normal_instance_conv (Γ ,,, Δ') T
      (tSort (subst_instance_sort u sd)) hi hTLc hTR).
    assert (hcc' : cumul_ctx Σ
      (Γ ,,, (Δ' ,, vass na (subst_instance_sort u sd) T@[v]))
      (Γ ,,, (Δ ,, vass na (subst_instance_sort u sd) T@[u]))).
    { constructor; [exact hcc|].
      eapply all_decls_alpha_vass; [reflexivity|].
      split; [|exact hTLc].
      eapply cumulSpec0_change_pb. now apply cumul_Sym. }
    rw -(subst_app_telescope [i] s 0) in hc.
    rw -(subst_app_telescope [i'] s' 0) in hr.
    specialize (ih u v (i :: s) (i' :: s')
      (Δ ,, vass na (subst_instance_sort u sd) T@[u])
      (Δ' ,, vass na (subst_instance_sort u sd) T@[v])
      (pars ++ [i]) (pars' ++ [i']) inst inst' hi hwL hwR hcc' hsub'
      ltac:(constructor; exact hp) ltac:(constructor; exact hp') hc hr).
    destruct ih as [ss [ss' [hcs [hcs' hss]]]].
    exists ss, ss'.
    rw -!app_assoc in hcs, hcs'. cbn.
    rw /app_context -!app_assoc. exact (hcs, (hcs', hss)).
  Unshelve. all: exact Conv.
Qed.

(** The walk from its two ends: one telescope, two instances, two argument
    lists related by the comparison at the left instance. *)
Theorem conv_subslet2_instances {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ (Θ : context) u v args args' :
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  wf_local Σ Γ ->
  wf_local Σ (Γ ,,, subst_instance u Θ) ->
  wf_local Σ (Γ ,,, subst_instance_at u v Θ) ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (List.rev (subst_instance u Θ)) ->
  ctx_inst (typing Σ) Γ args' (List.rev (subst_instance v Θ)) ->
  ∑ ss ss',
    context_subst (subst_instance u Θ) args ss ×
    context_subst (subst_instance v Θ) args' ss' ×
    conv_subslet2 (Σ := Σ) Γ ss ss'
      (subst_instance u Θ) (subst_instance v Θ).
Proof.
  intros hi hwΓ hwL hwR hc hr.
  assert (heq : ctx_sorts_eq (subst_instance_at u v Θ) (subst_instance v Θ))
    by exact (ctx_sorts_eq_at u v Θ).
  assert (hrAt : ctx_inst (typing Σ) Γ args'
    (List.rev (subst_instance_at u v Θ))).
  { eapply ctx_inst_sorts_eq; [|exact hr].
    apply All2_rev. clear -heq.
    induction heq as [|d d' Ξ Ξ' hd h ih]; constructor; [|exact ih].
    destruct hd as [en [eb et]]. repeat split; congruence. }
  pose proof (h := conv_subslet2_instances_aux wfΣ Γ (List.rev Θ)
    u v [] [] [] [] [] [] args args' hi).
  rw !subst_instance_rev !List.rev_involutive in h.
  rw /subst_instance_at -map_rev !List.rev_involutive
    !subst_telescope_empty in h.
  rw /subst_instance_at -map_rev in hrAt.
  specialize (h hwL hwR (cumul_ctx_pb_refl hwΓ) (conv_subslet2_nil Γ)
    context_subst_nil context_subst_nil hc hrAt).
  destruct h as [ss [ss' [hcs [hcs' hss]]]].
  cbn in hcs, hcs'.
  exists ss, ss'.
  unfold app_context in hcs, hcs', hss.
  rw !app_nil_r in hcs, hcs', hss.
  unfold subst_instance_at in heq.
  exact (hcs, (context_subst_sorts_eq _ _ _ _ heq hcs',
    conv_subslet2_retype_right (ctx_sorts_eq_data_eq heq) hss)).
Qed.

(** The walk splits a spine along the declared telescope, so its index half
    lives under the substitution the PARAMETERS make, whereas the predicate
    context is written with the parameters substituted into the expanded
    indices.  The two are the same context: expanding the lets of the
    parameters is what the parameter substitution does to them. *)
Lemma subst_context_params_expand_lets u (mdecl : mutual_inductive_body)
    (idecl : one_inductive_body) params sparams :
  context_assumptions (ind_params mdecl) = #|params| ->
  context_subst (subst_instance u (ind_params mdecl)) params sparams ->
  subst_context sparams 0 (subst_instance u (ind_indices idecl)) =
  subst_context (List.rev params) 0
    (subst_instance u (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))).
Proof.
  intros hnp hsub.
  assert (hcapars : context_assumptions (subst_instance u (ind_params mdecl))
    = #|List.rev params|) by (rw List.length_rev -hnp; len).
  rw (context_subst_subst_extended_subst _ _ _ hsub).
  rw (subst_context_map_subst_expand_lets _ _ _ hcapars).
  now rw subst_instance_expand_lets_ctx.
Qed.

(** Splitting the walk at the parameters.  What the walk relates is a
    substitution for the whole declared telescope; its index half is a
    substitution for the predicate context, and its parameter half is what the
    expansion of the parameters' lets consumes. *)
Lemma conv_subslet2_indices {cf : checker_flags} {Σ : global_env_ext} Γ
    (mdecl : mutual_inductive_body) (idecl : one_inductive_body)
    u v params params' sparams sparams' sind sind' :
  context_assumptions (ind_params mdecl) = #|params| ->
  context_assumptions (ind_params mdecl) = #|params'| ->
  #|sind| = #|ind_indices idecl| ->
  #|sind'| = #|ind_indices idecl| ->
  context_subst (subst_instance u (ind_params mdecl)) params sparams ->
  context_subst (subst_instance v (ind_params mdecl)) params' sparams' ->
  conv_subslet2 (Σ := Σ) Γ (sind ++ sparams) (sind' ++ sparams')
    (ind_telescope mdecl idecl u) (ind_telescope mdecl idecl v) ->
  conv_subslet2 (Σ := Σ) Γ sind sind'
    (subst_context (List.rev params) 0
       (subst_instance u
          (expand_lets_ctx (ind_params mdecl) (ind_indices idecl))))
    (subst_context (List.rev params') 0
       (subst_instance v
          (expand_lets_ctx (ind_params mdecl) (ind_indices idecl)))).
Proof.
  intros hnp hnp' hl hl' hsp hsp' h.
  rw /ind_telescope !subst_instance_app_ctx in h.
  assert (elen : #|subst_instance u (ind_indices idecl)|
    = #|subst_instance v (ind_indices idecl)|) by (len; lia).
  pose proof (hs := conv_subslet2_firstn (Σ := Σ) (Γ := Γ)
    (subst_instance u (ind_params mdecl)) (subst_instance v (ind_params mdecl))
    (subst_instance u (ind_indices idecl))
    (subst_instance v (ind_indices idecl)) elen h).
  assert (e1 : #|subst_instance u (ind_indices idecl)| = #|sind|)
    by (len; lia).
  assert (e2 : #|subst_instance v (ind_indices idecl)| = #|sind'|)
    by (len; lia).
  rw e1 e2 in hs.
  rw (firstn_app_left _ _ _ eq_refl) (skipn_all_app_eq _ _ _ eq_refl) in hs.
  rw (firstn_app_left _ _ _ eq_refl) (skipn_all_app_eq _ _ _ eq_refl) in hs.
  rw (subst_context_params_expand_lets u mdecl idecl params sparams hnp hsp)
     (subst_context_params_expand_lets v mdecl idecl params' sparams' hnp' hsp')
     in hs.
  exact hs.
Qed.

(** The substitution the predicate context asks for, on both sides at once.
    The walk relates the two spines along the declared telescope; its index
    half is the substitution for the index part of the predicate context, and
    the scrutinee extends both, which is the [as] binder the context ends
    with. *)
Lemma case_predicate_conv_subslet {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p p' mdecl idecl ps ps' c c'} :
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    p.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl
    idecl p'.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p') ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  cumulSpec0 typing Σ Γ Conv c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  ∑ sind sind',
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (p.(pindices) ++ [c]) (c :: sind) ×
    context_subst (case_predicate_context ci.(ci_ind) mdecl idecl p')
      (p'.(pindices) ++ [c']) (c' :: sind') ×
    conv_subslet2 (Σ := Σ) Γ (c :: sind) (c' :: sind')
      (case_predicate_context ci.(ci_ind) mdecl idecl p)
      (case_predicate_context ci.(ci_ind) mdecl idecl p').
Proof.
  intros hwΓ hd hside hside' hc hc' hu hargs hcc.
  pose proof (hsu := hside). pose proof (hsv := hside').
  destruct (case_predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd hside hc)
    as [na [sd [ty [Δidx [sind [epred [csind [ciind [subind [halpha hty]]]]]]]]]].
  destruct (case_predicate_spine_subst_split (wfΣ := wfΣ) hwΓ hd hside' hc')
    as [na' [sd' [ty' [Δidx' [sind' [epred' [csind' [ciind' [subind'
        [halpha' hty']]]]]]]]]].
  pose proof (halphaS := halpha). symmetry in halphaS.
  pose proof (halphaS' := halpha'). symmetry in halphaS'.
  destruct hsu as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel indinst
                   notcofin noprojs eqindices eqsort].
  destruct hsv as [eqnpars' wfpred' cu' wfpctx' convpctx' allowelim' elimrel'
                   indinst' notcofin' noprojs' eqindices' eqsort'].
  assert (hnp : context_assumptions (ind_params mdecl) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred). }
  assert (hnp' : context_assumptions (ind_params mdecl) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred'). }
  (* the walk along the declared telescope *)
  pose proof (hwL := fst (ept_ind_telescope (wfΣ := wfΣ) hwΓ hd cu)).
  pose proof (hwV := fst (ept_ind_telescope (wfΣ := wfΣ) hwΓ hd cu')).
  unfold ind_telescope in hwL, hwV.
  pose proof (hwR := wf_local_subst_instance_at wfΣ Γ p.(puinst) p'.(puinst)
    (ind_params mdecl ,,, ind_indices idecl) hu hwL hwV).
  destruct (conv_subslet2_instances wfΣ Γ
    (ind_params mdecl ,,, ind_indices idecl) p.(puinst) p'.(puinst)
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    hu hwΓ hwL hwR hargs indinst') as [ss [ss' [hcss [hcss' hss]]]].
  (* split each spine at the parameters *)
  pose proof (hcsu := hcss). pose proof (hcsv := hcss').
  rw !subst_instance_app_ctx /app_context in hcsu, hcsv.
  destruct (context_subst_app hcsu) as [hidx hpar].
  destruct (context_subst_app hcsv) as [hidx' hpar'].
  assert (hcau : context_assumptions (subst_instance p.(puinst)
    (ind_params mdecl)) = #|p.(pparams)|) by (len; lia).
  assert (hcav : context_assumptions (subst_instance p'.(puinst)
    (ind_params mdecl)) = #|p'.(pparams)|) by (len; lia).
  rw hcau in hidx, hpar. rw hcav in hidx', hpar'.
  rw (firstn_app_left _ _ _ eq_refl) in hpar.
  rw (firstn_app_left _ _ _ eq_refl) in hpar'.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx.
  rw (skipn_all_app_eq _ _ _ eq_refl) in hidx'.
  assert (hl1 : #|firstn #|subst_instance p.(puinst) (ind_indices idecl)| ss|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx); len).
  assert (hl2 : #|firstn #|subst_instance p'.(puinst) (ind_indices idecl)| ss'|
    = #|ind_indices idecl|) by (rw -(context_subst_length hidx'); len).
  (* the index halves of the two substitutions relate *)
  rw -(firstn_skipn #|subst_instance p.(puinst) (ind_indices idecl)| ss)
     -(firstn_skipn #|subst_instance p'.(puinst) (ind_indices idecl)| ss')
     in hss.
  pose proof (hind := conv_subslet2_indices (Σ := Σ) Γ mdecl idecl
    p.(puinst) p'.(puinst) p.(pparams) p'.(pparams) _ _ _ _
    hnp hnp' hl1 hl2 hpar hpar' hss).
  (* and they are the substitutions the two splits produced *)
  rw (subst_context_params_expand_lets p.(puinst) mdecl idecl _ _ hnp hpar)
     in hidx.
  rw (subst_context_params_expand_lets p'.(puinst) mdecl idecl _ _ hnp' hpar')
     in hidx'.
  pose proof (e := context_subst_fun
    (context_subst_alpha halphaS hidx) csind).
  pose proof (e' := context_subst_fun
    (context_subst_alpha halphaS' hidx') csind').
  rw e e' in hind.
  pose proof (hia := conv_subslet2_alpha hind halphaS halphaS').
  exists sind, sind'. rw epred epred'.
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind)|].
  split; [exact (context_subst_ass _ _ _ _ _ _ _ csind')|].
  refine (conv_subslet2_ass Γ Δidx Δidx' sind sind' na na' sd sd' ty ty' c c'
    hia _ _ _).
  - rw hty. exact hc.
  - rw hty'. exact hc'.
  - rw hty. exact hcc.
Qed.

(** The predicate comparison that [cumul_Case] asks for.  Three of its four
    components are already at hand: the walk over the declared telescope, the
    equality of the two instances, and the comparison of the two returns.  The
    fourth is the syntactic agreement of the two predicate contexts, which
    both sides inherit from the declaration they cache. *)
Lemma case_cumul_predicate {cf : checker_flags} {Σ : global_env_ext}
    {Γ ci p p' mdecl idecl ps ps'} :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    p.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl
    idecl p'.(pindices) (case_predicate_context ci.(ci_ind) mdecl idecl p') ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  cumulSpec0 typing Σ (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
    Conv p.(preturn) p'.(preturn) (tSort ps) ->
  cumul_predicate (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    (compare_universe Σ Conv) Γ p p'
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ps.
Proof.
  intros hside hside' hargs hu hret.
  destruct hside as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel
                     indinst notcofin noprojs eqindices eqsort].
  destruct hside' as [eqnpars' wfpred' cu' wfpctx' convpctx' allowelim'
                      elimrel' indinst' notcofin' noprojs' eqindices' eqsort'].
  rw (case_predicate_context_eq convpctx) in hret.
  refine (cumul_ctx_inst_impl hargs (fun _ _ _ h => h.1), (hu, (_, hret))).
  etransitivity; [exact convpctx|]. symmetry. exact convpctx'.
Qed.

(** A context whose declarations record the same types and bodies is
    interchangeable under any extension: the identity substitution carries
    each judgement of the extension across, one declaration at a time. *)
Lemma wf_local_data_eq_app {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Δ Ξ} Θ :
  normal_ctx_data_eq Δ Ξ -> wf_local Σ Ξ ->
  wf_local Σ (Δ ,,, Θ) -> wf_local Σ (Ξ ,,, Θ).
Proof.
  intros he hwΞ.
  induction Θ as [|d Θ ih]; intro hw; [exact hwΞ|].
  cbn in hw |- *.
  apply All_local_env_tip in hw as [hwΘ hjd].
  pose proof (hw' := ih hwΘ).
  assert (hdataF : normal_ctx_data_eq (Δ ,,, Θ) (Ξ ,,, Θ))
    by (unfold app_context; apply All2_app;
        [apply normal_ctx_data_eq_refl|exact he]).
  apply All_local_env_snoc; [exact hw'|].
  eapply lift_typing_impl; [exact hjd|].
  intros tm T htm. exact (normal_ctx_data_eq_typing wfΣ hdataF hw' htm).
Qed.

(** The three transports a bridge gives under a common extension.  A neutral
    node reads the right side's judgements over the left context, and the
    ones it reads live under the binders the node opens, so the bridge has to
    reach past them: the extension moves onto the bridge's own context, which
    differs from the right base by its annotations alone, and context
    conversion carries it the rest of the way. *)
Lemma normal_ctx_bridge_wf_local_app {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ} Θ :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  wf_local Σ (Δ ,,, Θ) -> wf_local Σ (Γ ,,, Θ).
Proof.
  intros [Ξ0 [hm0 [he0 hw0]]] hwΓ hw.
  pose proof (hwΞ := wf_local_data_eq_app wfΣ Θ he0 hw0 hw).
  exact (context_cumulativity_wf_local (conv_ctx_cumul_ctx (fst hm0))
    hwΓ hwΞ).1.
Qed.

Lemma normal_ctx_bridge_typing_app {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) {Γ Δ Θ t T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  wf_local Σ (Δ ,,, Θ) ->
  typing Σ (Δ ,,, Θ) t T -> typing Σ (Γ ,,, Θ) t T.
Proof.
  intros [Ξ0 [hm0 [he0 hw0]]] hwΓ hw ht.
  pose proof (hwΞ := wf_local_data_eq_app wfΣ Θ he0 hw0 hw).
  assert (hdataF : normal_ctx_data_eq (Δ ,,, Θ) (Ξ0 ,,, Θ))
    by (unfold app_context; apply All2_app;
        [apply normal_ctx_data_eq_refl|exact he0]).
  pose proof (htΞ := normal_ctx_data_eq_typing wfΣ hdataF hwΞ ht).
  destruct (context_cumulativity_wf_local (conv_ctx_cumul_ctx (fst hm0))
    hwΓ hwΞ) as [hwΓΘ hcc].
  exact (context_cumulativity_typing hcc hwΓΘ htΞ).
Qed.

(** A spine instantiating a telescope moves with the bridge as well, which is
    the one premise of the side conditions that is a judgement. *)
Lemma ctx_inst_bridge {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ Δ args Ξ} :
  normal_ctx_bridge Σ Γ Δ ->
  ctx_inst (typing Σ) Δ args Ξ -> ctx_inst (typing Σ) Γ args Ξ.
Proof.
  intros hm h.
  induction h as [|na sd t i inst Ξ' hty h ih|na sd b t inst Ξ' h ih];
    constructor.
  - exact (normal_ctx_bridge_typing wfΣ hm hty).
  - exact ih.
  - exact ih.
Qed.

(** The two bundles a case node carries move with the bridge as well.  Neither
    is a judgement, but what is a judgement inside them is one of the three
    transports above: the well formedness of a context the node opens, a
    spine instantiating a telescope, and the typing of a branch's body and
    type under the branch's own context. *)
Lemma case_side_conditions_bridge {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Δ ci p ps md id indices predctx} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci p ps md id
    indices predctx ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    indices predctx.
Proof.
  intros hm hwΓ [eqnp wfp cu wfpc convpc ae er ii ncf np ie se].
  constructor; try assumption.
  - exact (normal_ctx_bridge_wf_local_app wfΣ predctx hm hwΓ wfpc).
  - exact (ctx_inst_bridge wfΣ hm ii).
Qed.

Lemma case_branch_typing_bridge {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Δ ci p ps md id ptm brs} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Γ ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Δ ci p ps md id
    ptm brs ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    ptm brs.
Proof.
  intros hm hwΓ [wfb hbrs].
  constructor; [exact wfb|].
  eapply All2i_impl; [exact hbrs|].
  intros i cdecl br [ebc [hwb [hbody htype]]].
  cbn in hwb, hbody, htype |- *.
  refine (ebc, (_, (_, _))).
  - exact (normal_ctx_bridge_wf_local_app wfΣ _ hm hwΓ hwb).
  - exact (normal_ctx_bridge_typing_app wfΣ hm hwΓ hwb hbody).
  - exact (normal_ctx_bridge_typing_app wfΣ hm hwΓ hwb htype).
Qed.

(** A comparison may be read at any type its left side has: the two types are
    joined by the uniqueness of a term's type, and the comparison travels
    along that join.  A neutral case needs this twice, once for its scrutinee,
    whose comparison arrives at the type the walk assigned it rather than at
    the inductive it is eliminated at, and once for the node itself, whose
    congruence concludes at the result type rather than at the type the
    derivation records. *)
Lemma conversion_retype {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ pb t u A B} :
  cumulSpec0 typing Σ Γ pb t u A -> typing Σ Γ t B ->
  cumulSpec0 typing Σ Γ pb t u B.
Proof.
  intros h htB.
  exact (conversion_along_cumul_path Γ pb t u A B
    (typing_unique_path wfΣ Γ t A B (cumul_typing wfΣ _ _ _ _ _ h).1 htB) h).
Qed.

Lemma All2i_All2_forget {A B} {P : nat -> A -> B -> Type}
    {Q : A -> B -> Type} {n l l'} :
  All2i P n l l' -> (forall i x y, P i x y -> Q x y) -> All2 Q l l'.
Proof. intros h f. induction h; constructor; eauto. Qed.

Lemma nfNil_eqb_shape {cf : checker_flags} {Σ : global_env_ext} {n} :
  normal_form_eqb Σ nfNil n = true -> n = nfNil.
Proof. intro h. destruct n; cbn in h; try discriminate h. reflexivity. Qed.

Lemma nfCase_eqb_shape {cf : checker_flags} {Σ : global_env_ext}
    {i np r so u a ctx pr bs c ts n} :
  normal_form_eqb Σ (nfCase i np r so u a ctx pr bs c ts) n = true ->
  ∑ i' np' r' so' u' a' ctx' pr' bs' c' ts',
    n = nfCase i' np' r' so' u' a' ctx' pr' bs' c' ts'.
Proof.
  intro h. destruct n; cbn in h; try discriminate h.
  do 11 eexists. reflexivity.
Qed.

(** The [Conv] form of the transport of a well formed extension.  The proof of
    the cumulative one goes through verbatim, since the only step that reads
    the relation is the one that carries a judgement across it. *)
Lemma context_conversion_wf_local {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ Γ' Ξ} :
  conv_ctx Σ Γ' Γ -> wf_local Σ Γ' -> wf_local Σ (Γ ,,, Ξ) ->
  (wf_local Σ (Γ' ,,, Ξ) × conv_ctx Σ (Γ' ,,, Ξ) (Γ ,,, Ξ))%type.
Proof.
  intros h w wΞ.
  eapply All_local_env_app_inv in wΞ as [_ wΞ].
  induction Ξ as [|d Ξ ih] in wΞ |- *.
  - split; [exact w|exact h].
  - apply All_local_rel_tip in wΞ as [wΞ hj].
    destruct (ih wΞ) as [w' h'].
    assert (hj' : lift_typing0 (typing Σ (Γ' ,,, Ξ))
                    (j_decl_s d (Some d.(decl_sort)))).
    { eapply lift_typing_impl; [exact hj|].
      intros tm T ht. exact (context_conversion_typing h' w' ht). }
    split.
    + exact (All_local_env_snoc w' hj').
    + constructor; [exact h'|exact (cumul_pb_decls_refl hj')].
Qed.

(** The case congruence at one context.  Every premise of the congruence is
    either a comparison of a component or data of one of the two sides; the
    only work left is to move the right predicate context's judgements onto
    the context the two comparisons are stated against, which differs from it
    by its annotations alone. *)
Lemma case_comparison_assembled {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : wf Σ) {Γ ci p p' c c' brs brs' mdecl idecl ps ps' typs Ξ} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  wf_local Σ Γ ->
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    p.(pindices) predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
    (case_motive predctx p) brs ->
  Σ ;;; Γ |- c : tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)) ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl
    idecl p'.(pindices) predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl idecl
    (case_motive predctx' p') brs' ->
  Σ ;;; Γ |- c' : tInd ci.(ci_ind) p'.(puinst) (p'.(pparams) ++ p'.(pindices)) ->
  compare_sort Σ Conv ps ps' -> compare_sort Σ Conv ps' ps ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices))
    (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) ->
  cumulSpec0 typing Σ Γ Conv c c'
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ->
  cumul_branches (fun Γ0 t u A => cumulSpec0 typing Σ Γ0 Conv t u A)
    Γ p brs brs' typs ->
  cumulSpec0 typing Σ (Γ ,,, predctx) Conv p.(preturn) p'.(preturn)
    (tSort ps) ->
  normal_ctx_data_eq predctx' Ξ ->
  wf_local Σ (Γ ,,, Ξ) ->
  cumul_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx) ->
  cumul_ctx Σ (Γ ,,, predctx) (Γ ,,, Ξ) ->
  cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (tCase ci p' c' brs')
    (case_type predctx p p.(pindices) c).
Proof.
  intros predctx predctx' hwΓ hd hret hside hbr hc hret' hside' hbr' hc'
    esort es hu hargs cscrut cbrs cret hdata hwΞ hcc hcc2.
  assert (hdataF : normal_ctx_data_eq (Γ ,,, predctx') (Γ ,,, Ξ))
    by (unfold app_context; apply All2_app;
        [exact hdata|exact normal_ctx_data_eq_refl]).
  pose proof (hretΞ := normal_ctx_data_eq_typing wfΣ hdataF hwΞ hret').
  destruct (case_predicate_conv_subslet wfΣ hwΓ hd hside hside' hc hc' hu
    hargs cscrut) as [sind [sind' [hτ [hτ' hsub]]]].
  exact (case_comparison_step (wfΣ := wfΣ) hd hret hside hbr hc hret' hside'
    hbr' hc' esort (case_cumul_predicate hside hside' hargs hu cret) cscrut
    cbrs hτ hτ' (conv_subslet2_retype_right hdata hsub) hretΞ hcc hcc2
    cret es).
Qed.

(** Inversion for a neutral fixed point.  One rule builds this node, so no
    side condition is needed to pin it down: the form determines the index,
    and the derivation hands back the block, the definition the index selects
    and the spine of arguments. *)
Lemma normal_derivation_neutral_fix_inv {cf : checker_flags}
    {Σ : global_env_ext} {Γ t idx nds nargs T s} :
  normal_derivation Σ (nj_neutral Γ t (nfFix idx nds nargs) T s) ->
  ∑ mfix decl args A',
    t = mkApps (tFix mfix idx) args ×
    nth_error mfix idx = Some decl ×
    typing Σ Γ (mkApps (tFix mfix idx) args) A' ×
    fix_guard Σ Γ mfix ×
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
    wf_fixpoint Σ mfix ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ decl.(dtype) args nargs A'.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H; intros; subst.
  exists mfix, decl, args, A.
  refine (eq_refl, (_, (_, (_, (_, (_, (_, (_, _))))))));
    eassumption.
Qed.

(** Inversion for a block walk, keyed on the list of definitions it visits.
    It is the counterpart, for the third list a node can carry, of the
    inversions for a context walk and for a branch walk. *)
Definition normal_mfix_inv_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_mfix Γ Ξ defs n =>
      (defs = [] -> n = nfNil) ×
      (forall d ds, defs = d :: ds ->
        ∑ nty nty_lift nb nds,
          n = nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg)
            d.(dsort) nty nb) nds ×
          deep_type Σ Γ d.(dtype) nty d.(dsort) ×
          deep_normal Σ (Γ ,,, Ξ) d.(dbody) nb
            (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort) ×
          deep_mfix Σ Γ Ξ ds nds)
  | _ => unit
  end.

Lemma normal_derivation_mfix_inv {cf : checker_flags} Σ j
    (h : normal_derivation Σ j) : normal_mfix_inv_property Σ j.
Proof.
  induction h; cbn [normal_mfix_inv_property] in *; try exact tt.
  - split; [reflexivity|intros; discriminate].
  - split; [intro eq; discriminate eq|].
    intros d0 ds0 eq. injection eq as <- <-.
    exists nty, nty_lift, nb, nds.
    refine (eq_refl, (_, (_, _))); eassumption.
Qed.

(** A block whose definitions compare: each declared type by its own
    comparison, each body by the comparison of its normal form.  The sort and
    the recursive argument a definition records are duplicated data that the
    congruence compares itself. *)
Fixpoint mfix_comparison_sound {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfMfix _ _ _ nty nb) tail =>
      DeepTypeContextComparisonAt Σ nty ×
      DeepNormalContextComparisonAt Σ nb ×
      mfix_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Inversion for an application spine.  A spine walks its type through
    weak-head steps until it reaches a product, so what the inversion has to
    hand back beside the components of the argument it consumes is the means
    to move the head from the type the walk started at to the type it reached:
    each step carries the conversion that justifies its change of type, so
    the composite is a retyping of the head. *)
Definition normal_spine_inv_property {cf : checker_flags}
    (Σ : global_env_ext) (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ T args n A =>
      (n = nfNil -> args = [] ×
        (forall g, typing Σ Γ g T -> typing Σ Γ g A)) ×
      (forall r sa sb nA nB narg rest,
        n = nfCons (nfArg r sa sb nA nB narg) rest ->
        ∑ a args0,
          args = a :: args0 ×
          r = a.(aa_name).(binder_relevance) ×
          sa = a.(aa_sdom) × sb = a.(aa_scod) ×
          deep_type Σ Γ a.(aa_dom) nA a.(aa_sdom) ×
          deep_type Σ (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
            a.(aa_cod) nB a.(aa_scod) ×
          deep_normal Σ Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom) ×
          deep_spine Σ Γ (a.(aa_cod){0 := a.(aa_arg)}) args0 rest A ×
          (forall g, typing Σ Γ g T ->
            typing Σ Γ g (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod)
              a.(aa_dom) a.(aa_cod))))
  | _ => unit
  end.

Lemma normal_derivation_spine_inv {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) j
    (h : normal_derivation Σ j) : normal_spine_inv_property Σ j.
Proof.
  induction h; cbn [normal_spine_inv_property] in *; try exact tt.
  - (* the empty spine *)
    split; [intros _; exact (eq_refl, fun g hg => hg)|intros; discriminate].
  - (* one argument consumed *)
    split; [intro eq; discriminate eq|].
    intros r sa sb nA' nB' narg' rest eq. injection eq as <- <- <- <- <- <-.
    exists a, args. subst rest.
    refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (_, (_, (_,
      (_, fun g hg => hg))))))));
      eassumption.
  - (* a step of the type, which the head is retyped along *)
    split.
    + intros en. destruct (IHh2.1 en) as [eargs hret].
      refine (eargs, fun g hg => hret g _).
      eapply type_Cumul; [exact hg|
        exact (cumul_typing wfΣ _ _ _ _ _ c).2|exact c].
    + intros r sa sb nA' nB' narg' rest en.
      destruct (IHh2.2 r sa sb nA' nB' narg' rest en)
        as [a [args0 [eargs [er [esa [esb [hA [hB [harg [hsp hret]]]]]]]]]].
      exists a, args0.
      refine (eargs, (er, (esa, (esb, (hA, (hB, (harg, (hsp, _)))))))).
      intros g hg. apply hret.
      eapply type_Cumul; [exact hg|
        exact (cumul_typing wfΣ _ _ _ _ _ c).2|exact c].
Qed.

(** A spine whose arguments compare: each argument's domain and codomain by
    their own comparison, and the argument itself by the comparison of its
    normal form. *)
Fixpoint spine_comparison_sound {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons (nfArg _ _ _ nA nB narg) tail =>
      DeepTypeContextComparisonAt Σ nA ×
      DeepTypeContextComparisonAt Σ nB ×
      DeepNormalContextComparisonAt Σ narg ×
      spine_comparison_sound Σ tail
  | _ => Empty_set
  end.

(** Two spines whose normal forms agree carry a conversion of their two heads
    along, one application node at a time.  Each step is the application
    congruence, at the node the left spine records; the annotations the right
    node carries are brought over by the same alpha step a single application
    already uses. *)
Theorem deep_spine_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ :
  forall nargs nargs' T T' A B args args' f g,
  normal_ctx_bridge Σ Γ Δ ->
  deep_spine Σ Γ T args nargs A ->
  deep_spine Σ Δ T' args' nargs' B ->
  normal_form_eqb Σ nargs nargs' = true ->
  spine_comparison_sound Σ nargs ->
  typing Σ Γ f T -> typing Σ Δ g T' ->
  cumulSpec0 typing Σ Γ Conv f g T ->
  cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g args') A.
Proof.
  intro nargs. induction nargs;
    intros nargs' T T' A B args args' f g hm hL hR e hsound htf htg cfg;
    cbn [spine_comparison_sound] in hsound; try solve [destruct hsound].
  - (* both spines are exhausted, and the conversion is read at the type the
       two walks have reached *)
    destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct ((normal_derivation_spine_inv wfΣ _ hL).1 eq_refl) as [-> hretL].
    destruct ((normal_derivation_spine_inv wfΣ _ hR).1 eq_refl) as [-> _].
    exact (conversion_retype wfΣ cfg (hretL f htf)).
  - (* one more argument on each side *)
    destruct nargs'; cbn [normal_form_eqb] in e; try discriminate.
    destruct nargs1; try solve [destruct hsound].
    destruct hsound as [hDom [hCod [hArg hrest]]].
    destruct nargs'1; cbn [normal_form_eqb] in e; try discriminate.
    apply andb_true_iff in e as [e0 eTail].
    apply andb_true_iff in e0 as [e1 eArg].
    apply andb_true_iff in e1 as [e2 eCod].
    apply andb_true_iff in e2 as [e3 eDom].
    apply andb_true_iff in e3 as [e4 eSB].
    apply andb_true_iff in e4 as [eRel eSA].
    apply eqb_eq in eRel.
    destruct ((normal_derivation_spine_inv wfΣ _ hL).2 _ _ _ _ _ _ _ eq_refl)
      as [a [args0 [-> [erL [esaL [esbL [hAL [hBL [hargL [hspL hretL]]]]]]]]]].
    destruct ((normal_derivation_spine_inv wfΣ _ hR).2 _ _ _ _ _ _ _ eq_refl)
      as [b [args0' [-> [erR [esaR [esbR [hAR [hBR [hargR [hspR hretR]]]]]]]]]].
    subst.
    cbn [mkApps].
    (* both heads are retyped at the product their own walk reached *)
    pose proof (htfP := hretL f htf).
    pose proof (htgP := hretR g htg).
    pose proof (cfgP := conversion_retype wfΣ cfg htfP).
    pose proof (hwL := typing_wf_local (deep_type_has_type Σ _ _ _ _ hBL)).
    pose proof (hwR := typing_wf_local (deep_type_has_type Σ _ _ _ _ hBR)).
    pose proof (hjL := (All_local_env_tip hwL).2).
    pose proof (cA := hDom Γ Δ _ _ _ _ _ hm hAL hAR eDom).
    pose proof (hmCod := normal_ctx_bridge_vass wfΣ hm hwL hwR erR cA eSA).
    pose proof (cB := hCod _ _ _ _ _ _ _ hmCod hBL hBR eCod).
    pose proof (cArg := hArg Γ Δ _ _ _ _ _ _ _ _ _ _ hm hargL hargR eArg
      (normal_derivation_typing Σ _ hargL)).
    (* the right node is typed on its own side, and the bridge carries that
       typing over, which is what the alpha step of the congruence needs *)
    assert (htgApp : typing Σ Δ (mkApp b g) ((aa_cod b){0 := aa_arg b})).
    { unfold mkApp. eapply type_App;
        [exact (All_local_env_tip hwR).2|
         exact (deep_type_has_type Σ _ _ _ _ hBR)|exact htgP|
         exact (normal_derivation_typing Σ _ hargR)]. }
    assert (htfApp : typing Σ Γ (mkApp a f) ((aa_cod a){0 := aa_arg a})).
    { unfold mkApp. eapply type_App;
        [exact hjL|exact (deep_type_has_type Σ _ _ _ _ hBL)|exact htfP|
         exact (normal_derivation_typing Σ _ hargL)]. }
    pose proof (htgAppΓ := normal_ctx_bridge_typing wfΣ hm htgApp).
    pose proof (cStep := normal_app_comparison_step_of_result_conv wfΣ Γ
      (aa_name a) (aa_name b) (aa_sdom a) (aa_sdom b) (aa_scod a) (aa_scod b)
      (aa_dom a) (aa_dom b) (aa_cod a) (aa_cod b) f g (aa_arg a) (aa_arg b)
      ((aa_cod a){0 := aa_arg a})
      hjL (deep_type_has_type Σ _ _ _ _ hBL) cA cB cfgP cArg
      htfApp htgAppΓ erR eSA eSB).
    exact (IHnargs2 _ _ _ _ _ _ _ _ _ hm hspL hspR eTail hrest
      htfApp htgApp cStep).
Qed.

(** The half of a block comparison that needs only the ambient bridge: the
    declared types, the binder annotations and the recorded sorts.  It comes
    first because it is what BUILDS the bridge for the block's own context,
    which the comparison of the bodies then needs. *)
Lemma deep_mfix_types_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds',
  normal_ctx_bridge Σ Γ Δ ->
  deep_mfix Σ Γ Ξ mfix nds ->
  deep_mfix Σ Δ Ξ' mfix' nds' ->
  normal_form_eqb Σ nds nds' = true ->
  mfix_comparison_sound Σ nds ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    normal_sort_eqb Σ d.(dsort) d'.(dsort) = true) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hm hL hR e hsound.
  - pose proof ((normal_derivation_mfix_inv Σ _ hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
      as [nty' [ntyl' [nb' [nds0' [-> _]]]]].
    discriminate e.
  - destruct ((normal_derivation_mfix_inv Σ _ hL).2 d ds eq_refl)
      as [nty [ntyl [nb [nds0 [-> [hty [hbody hrest]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_mfix_inv Σ _ hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
        as [nty' [ntyl' [nb' [nds0' [-> [hty' [hbody' hrest']]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel.
      cbn [mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [_ hrestSound]].
      constructor; [|exact (ih ds' nds0 nds0' hm hrest hrest' eTail
        hrestSound)].
      exact (hTy Γ Δ _ _ nty' _ _ hm hty hty' eType, (eRel, eSort)).
Qed.

(** A block's context is built by [fix_context], which walks the very list
    being compared and lifts each declared type past the definitions before
    it.  So the bridge for it is built one definition at a time, along the
    list, with the ambient context growing; [Θ] is what has been built so far,
    and the index the lifting uses is its length. *)
Lemma fix_context_gen_cons (k : nat) (d : def sort term) (ds : mfixpoint) :
  fix_context_gen k (d :: ds) =
  fix_context_gen (S k) ds ++ [vass d.(dname) d.(dsort) (lift0 k d.(dtype))].
Proof. reflexivity. Qed.

Lemma app_context_fix_context_gen_cons Γ k d ds :
  Γ ,,, fix_context_gen k (d :: ds) =
  (Γ ,, vass d.(dname) d.(dsort) (lift0 k d.(dtype)))
    ,,, fix_context_gen (S k) ds.
Proof.
  unfold app_context. rw fix_context_gen_cons. now rw -app_assoc.
Qed.

Lemma normal_ctx_bridge_fix_context_gen {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ :
  forall mfix mfix' Θ Θ',
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ') ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  wf_local Σ (Δ ,,, Θ' ,,, fix_context_gen #|Θ| mfix') ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    normal_sort_eqb Σ d.(dsort) d'.(dsort) = true) mfix mfix' ->
  normal_ctx_bridge Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix)
    (Δ ,,, Θ' ,,, fix_context_gen #|Θ| mfix').
Proof.
  induction mfix as [|d ds ih];
    intros mfix' Θ Θ' hm hwL hwR hall.
  - depelim hall. exact hm.
  - depelim hall. destruct p as [cty [ename esort]].
    rw app_context_fix_context_gen_cons in hwL.
    rw app_context_fix_context_gen_cons in hwR.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwdR := wf_local_app_l _ _ _ hwR).
    pose proof (hwΓΘ := (All_local_env_tip hwdL).1).
    pose proof (hwΓ := wf_local_app_l _ _ _ hwΓΘ).
    (* the comparison of the two declared types stands in the ambient
       context, so it has to be lifted past the definitions already added *)
    assert (cty' : cumulSpec0 typing Σ (Γ ,,, Θ) Conv
      (lift0 #|Θ| d.(dtype)) (lift0 #|Θ| y.(dtype)) (tSort d.(dsort)))
      by exact (weakening_cumulSpec0_0 (Γ' := Θ) hwΓΘ
        (wf_local_closed_context hwΓ) cty).
    pose proof (hmStep := normal_ctx_bridge_vass wfΣ hm hwdL hwdR
      ename cty' esort).
    rw !app_context_fix_context_gen_cons.
    exact (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
      (Θ' ,, vass y.(dname) y.(dsort) (lift0 #|Θ| y.(dtype)))
      hmStep hwL hwR hall).
Qed.

(** The bridge for the two blocks' own contexts, which is what the comparison
    of their bodies is read in. *)
Theorem normal_ctx_bridge_fix_context {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ mfix mfix' :
  normal_ctx_bridge Σ Γ Δ ->
  wf_local Σ (Γ ,,, fix_context mfix) ->
  wf_local Σ (Δ ,,, fix_context mfix') ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    normal_sort_eqb Σ d.(dsort) d'.(dsort) = true) mfix mfix' ->
  normal_ctx_bridge Σ (Γ ,,, fix_context mfix) (Δ ,,, fix_context mfix').
Proof.
  intros hm hwL hwR hall.
  exact (normal_ctx_bridge_fix_context_gen wfΣ Γ Δ mfix mfix' [] []
    hm hwL hwR hall).
Qed.

(** Two block walks whose normal forms agree compare definition by
    definition, which is what [cumul_mfixpoint] asks of a block.  The declared
    types are compared in the ambient contexts and the bodies under the
    block's own context, whose bridge is a parameter: [fix_context] is
    computed from the very list being compared, so building that bridge does
    not belong to this walk. *)
Theorem deep_mfix_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) Γ Δ Ξ Ξ' :
  forall mfix mfix' nds nds',
  normal_ctx_bridge Σ Γ Δ ->
  normal_ctx_bridge Σ (Γ ,,, Ξ) (Δ ,,, Ξ') ->
  deep_mfix Σ Γ Ξ mfix nds ->
  deep_mfix Σ Δ Ξ' mfix' nds' ->
  normal_form_eqb Σ nds nds' = true ->
  mfix_comparison_sound Σ nds ->
  All2 (fun d d' =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) d'.(dtype) (tSort d.(dsort)) ×
    cumulSpec0 typing Σ (Γ ,,, Ξ) Conv d.(dbody) d'.(dbody)
      (lift0 #|Ξ| d.(dtype)) ×
    d.(rarg) = d'.(rarg) ×
    eq_binder_annot d.(dname) d'.(dname) ×
    compare_sort Σ Conv d.(dsort) d'.(dsort)) mfix mfix'.
Proof.
  induction mfix as [|d ds ih];
    intros mfix' nds nds' hm hmΞ hL hR e hsound.
  - pose proof ((normal_derivation_mfix_inv Σ _ hL).1 eq_refl) as ->.
    destruct mfix' as [|d' ds']; [constructor|].
    destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
      as [nty' [ntyl' [nb' [nds0' [-> _]]]]].
    discriminate e.
  - destruct ((normal_derivation_mfix_inv Σ _ hL).2 d ds eq_refl)
      as [nty [ntyl [nb [nds0 [-> [hty [hbody hrest]]]]]]].
    destruct mfix' as [|d' ds'].
    + pose proof ((normal_derivation_mfix_inv Σ _ hR).1 eq_refl) as ->.
      discriminate e.
    + destruct ((normal_derivation_mfix_inv Σ _ hR).2 d' ds' eq_refl)
        as [nty' [ntyl' [nb' [nds0' [-> [hty' [hbody' hrest']]]]]]].
      cbn [normal_form_eqb] in e.
      apply andb_true_iff in e as [e0 eTail].
      apply andb_true_iff in e0 as [e1 eBody].
      apply andb_true_iff in e1 as [e2 eType].
      apply andb_true_iff in e2 as [e3 eSort].
      apply andb_true_iff in e3 as [eRel eRarg].
      apply eqb_eq in eRel. apply eqb_eq in eRarg.
      cbn [mfix_comparison_sound] in hsound.
      destruct hsound as [hTy [hBody hrestSound]].
      constructor; [|exact (ih ds' nds0 nds0' hm hmΞ hrest hrest' eTail
        hrestSound)].
      refine (hTy Γ Δ _ _ nty' _ _ hm hty hty' eType, (_, (eRarg, (eRel, _)))).
      * exact (hBody (Γ ,,, Ξ) (Δ ,,, Ξ') _ _ _ _ nb' ntyl ntyl' _ _ _
          hmΞ hbody hbody' eBody (normal_derivation_typing Σ _ hbody)).
      * now apply normal_sort_eqb_spec.
Qed.

(** Inversion for the empty rule.  It is the mirror of the one above: the
    relevance of the declared inductive is what tells the two rules apart,
    and here it rules out the relevant one. *)
Lemma normal_derivation_neutral_case_empty_inv {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ t ind npar r pso ni nparams nctx nret nc T s md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  normal_derivation Σ (nj_neutral Γ t
    (nfCase ind npar r pso ni nparams nctx nret nfNil nc nfNil) T s) ->
  ∑ ci p c md' id' nI,
    t = tCase ci p c [] ×
    ci.(ci_ind) = ind × ci.(ci_npar) = npar × ci.(ci_relevance) = r ×
    p.(psort) = pso × ni = normal_instance p.(puinst) ×
    declared_inductive Σ ci.(ci_ind) md' id' ×
    id'.(ind_ctors) = [] ×
    typing Σ Γ (tCase ci p c [])
      (case_result_type ci md' id' p p.(pindices) c) ×
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
      md' id' p.(pindices)
      (case_predicate_context ci.(ci_ind) md' id' p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
      md' id' (case_predicate_term ci md' id' p) [] ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md' id' p.(puinst))) nparams ×
    deep_context Σ Γ (case_predicate_context ci.(ci_ind) md' id' p) nctx ×
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
      p.(preturn) nret s ×
    deep_normal Σ Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sProp.
Proof.
  intros hd hrel h. dependent induction h; eauto; try congruence.
  - (* the relevant rule builds its case at a relevant inductive *)
    exfalso.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    injection H; intros; subst.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
  - injection H; intros; subst.
    exists ci, p, c, mdecl, idecl, nI.
    refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (_, (_, (_, (_, (_, (_, (_, (_, (_, _))))))))))))))); eassumption.
Qed.

(** Inversion for a neutral case.  Two rules build a case node whose tests are
    empty, and they fix opposite relevances for the declared inductive, so the
    relevant one is pinned by that equation. *)
Lemma normal_derivation_neutral_case_inv {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ)
    {Γ t ind npar r pso ni nparams nctx nret nbs nc
     T s md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  normal_derivation Σ (nj_neutral Γ t
    (nfCase ind npar r pso ni nparams nctx nret nbs nc nfNil) T s) ->
  ∑ ci p c brs md' id' si sI nI Tc nTc,
    t = tCase ci p c brs ×
    ci.(ci_ind) = ind × ci.(ci_npar) = npar × ci.(ci_relevance) = r ×
    p.(psort) = pso × ni = normal_instance p.(puinst) ×
    declared_inductive Σ ci.(ci_ind) md' id' ×
    typing Σ Γ (tCase ci p c brs)
      (case_result_type ci md' id' p p.(pindices) c) ×
    typing Σ Γ c
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
      md' id' p.(pindices)
      (case_predicate_context ci.(ci_ind) md' id' p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
      md' id' (case_predicate_term ci md' id' p) brs ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope md' id' p.(puinst))) nparams ×
    deep_context Σ Γ (case_predicate_context ci.(ci_ind) md' id' p) nctx ×
    deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) md' id' p)
      p.(preturn) nret s ×
    deep_branches Σ Γ ci md' id' p 0 id'.(ind_ctors) brs nbs ×
    normal_derivation Σ (nj_neutral Γ c nc Tc si) ×
    deep_type_whnf Σ Γ
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sI ×
    deep_type Σ Γ Tc nTc si ×
    normal_form_eqb Σ nI nTc = true.
Proof.
  intros hd hrel h. dependent induction h; eauto; try congruence.
  - injection H; intros; subst.
    exists ci, p, c, brs, mdecl, idecl, si, sI, nI, Tc, nTc.
    exact (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
      (d, (t, (t0, (c0, (c1, (h2, (h3, (h4, (h5, (h7, (h6, (h8, e0)))))))))))))))))).
  - (* The empty-branch rule builds a case at an irrelevant inductive, which
       the relevance hypothesis rules out. *)
    exfalso.
    pose proof hd as hd1. pose proof d as hd2.
    unshelve eapply declared_inductive_to_gen in hd1; tea.
    unshelve eapply declared_inductive_to_gen in hd2; tea.
    injection H; intros; subst.
    destruct (declared_inductive_inj hd1 hd2) as [_ ->]. congruence.
Qed.

(** Inversion for a neutral case that carries two test forms.  Only the rule
    for an irrelevant singleton elimination builds a case node whose tests are
    not empty, so the form alone pins it down, with no side condition: the
    derivation hands back the irrelevant-case data the node was built from,
    which carries the declarations and the typing of the node itself. *)
Lemma normal_derivation_neutral_case_irrel_inv {cf : checker_flags}
    {Σ : global_env_ext}
    {Γ t ind npar r pso ni nparams nctx nret nbs nc nl nr T s} :
  normal_derivation Σ (nj_neutral Γ t
    (nfCase ind npar r pso ni nparams nctx nret nbs nc
      (nfCons nl (nfCons nr nfNil))) T s) ->
  ∑ ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nI,
    t = tCase ci p c brs ×
    ci.(ci_ind) = ind × ci.(ci_npar) = npar × ci.(ci_relevance) = r ×
    p.(psort) = pso × ni = normal_instance p.(puinst) ×
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ×
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ×
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
      d.(ic_mdecl) d.(ic_idecl) p.(pindices)
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) ×
    case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p s
      d.(ic_mdecl) d.(ic_idecl)
      (case_predicate_term ci d.(ic_mdecl) d.(ic_idecl) p) brs ×
    deep_args Σ Γ (p.(pparams) ++ p.(pindices))
      (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams ×
    deep_context Σ Γ
      (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx ×
    deep_type Σ
      (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
      p.(preturn) nret s ×
    deep_branches Σ Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
      [d.(ic_cdecl)] [d.(ic_branch)] nbs ×
    deep_normal Σ Γ c nc
      (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sProp.
Proof.
  intro h. dependent induction h; eauto; try congruence.
  injection H; intros; subst.
  exists ci, p, c, brs, d, nI.
  refine (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl, (eq_refl,
    (_, (_, (_, (_, (_, (_, (_, (_, _))))))))))))));
    eassumption.
Qed.

(** A neutral case.  The comparison of the two nodes splits into the
    comparison of each component, each component's soundness turns it into a
    conversion, and the congruence assembles them; what the right side
    contributes besides its comparisons is its own typing, which the bridge
    carries over to the left context. *)
Theorem deep_neutral_case_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind npar rel pso ui
    nparams nctx nret nbs nc md id :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Relevant ->
  args_comparison_sound Σ nparams ->
  context_comparison_sound Σ nctx ->
  DeepTypeContextComparisonAt Σ nret ->
  branches_comparison_sound Σ nbs ->
  DeepNeutralContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hbrsS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  destruct (normal_derivation_neutral_case_inv wfΣ hd hrel ht) as
    [ci [p [c [brs [mdL [idL [siL [sIL [nIL [TcL [nTcL hLL]]]]]]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [htL [htcL [hsideL
    [hbrtL [hargsL [hctxL [hretL [hbrsL [hcL [hIL [hTcL eNIL]]]]]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_inv wfΣ hd hrel hw) as
    [ci2 [p2 [c2 [brs2 [mdR [idR [siR [sIR [nIR [TcR [nTcR hRR]]]]]]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [htR [htcR [hsideR
    [hbrtR [hargsR [hctxR [hretR [hbrsR [hcR [hIR [hTcR eNIR]]]]]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ esR].
  subst s s'.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hretTL := deep_type_has_type Σ _ _ _ _ hretL).
  pose proof (hretTR := deep_type_has_type Σ _ _ _ _ hretR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof (hpairs := deep_args_sound_pairwise Σ Γ Δ _ _ _ _ nparams nparams2
    hargsL hargsR eParams hparS).
  pose proof (hiL := normal_derivation_typing Σ _ hargsL).
  cbn [normalization_typing] in hiL.
  pose proof (hargs := cumul_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ _ _ _
    hm hiL hpairs).
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (deep_context_bridge_ext wfΣ Γ Δ Ξ0 _ _ _ _
    hm0 he0 hw0 hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR eRet).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ (Γ ,,, case_predicate_context ind md id p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs).
  { destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind md cdecl)) id.(ind_ctors) brs2).
  { destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  pose proof (cbrs := deep_branches_comparison wfΣ Γ Δ _ md id p p2
    id.(ind_ctors) 0 brs brs2 nbs nbs2 hm hbrsL hbrsR eBrs hbrsS hbcL hbcR).
  pose proof (cscrut0 := hscrutS Γ Δ c c2 TcL TcR siL siR nc2
    hm hcL hcR eScrut).
  pose proof (cscrut := conversion_retype wfΣ cscrut0 htcL).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  exact (conversion_retype wfΣ cstep (normal_derivation_typing Σ _ ht)).
Qed.

(** A neutral case on an inductive without constructors.  The argument is the
    one above with two substitutions: there are no branches to compare, and
    the scrutinee is a proof, so its comparison comes from the normal
    predicate and already stands at the inductive it is eliminated at. *)
Theorem deep_neutral_case_empty_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind npar rel pso ui
    nparams nctx nret nc md id :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  args_comparison_sound Σ nparams ->
  context_comparison_sound Σ nctx ->
  DeepTypeContextComparisonAt Σ nret ->
  DeepNormalContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nfNil nc nfNil).
Proof.
  intros hd hrel hparS hctxS hretS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  pose proof (nfNil_eqb_shape (Σ := Σ) eTests) as ->.
  pose proof (nfNil_eqb_shape (Σ := Σ) eBrs) as ->.
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hrel ht) as
    [ci [p [c [mdL [idL [nIL hLL]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hdL [ectL [htL [htcL [hsideL
    [hbrtL [hargsL [hctxL [hretL hcL]]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_empty_inv wfΣ hd hrel hw) as
    [ci2 [p2 [c2 [mdR [idR [nIR hRR]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hdR [ectR [htR [htcR [hsideR
    [hbrtR [hargsR [hctxR [hretR hcR]]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof hd as hdg. pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdg; tea.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdg hdLg) as [-> ->].
  destruct (declared_inductive_inj hdg hdRg) as [-> ->].
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2.
  pose proof (hu := proj1 (normal_instance_eqb_spec Σ _ _) eInst).
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ esR].
  subst s s'.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hretTL := deep_type_has_type Σ _ _ _ _ hretL).
  pose proof (hretTR := deep_type_has_type Σ _ _ _ _ hretR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof (hpairs := deep_args_sound_pairwise Σ Γ Δ _ _ _ _ nparams nparams2
    hargsL hargsR eParams hparS).
  pose proof (hiL := normal_derivation_typing Σ _ hargsL).
  cbn [normalization_typing] in hiL.
  pose proof (hargs := cumul_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ _ _ _
    hm hiL hpairs).
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (deep_context_bridge_ext wfΣ Γ Δ Ξ0 _ _ _ _
    hm0 he0 hw0 hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind md id p)
    (Δ ,,, case_predicate_context ind md id p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR eRet).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ (Γ ,,, case_predicate_context ind md id p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  pose proof (cscrut := hscrutS Γ Δ c c2 _ _ nc2 nIL nIR sProp sProp _
    hm hcL hcR eScrut htcL).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    All3_nil cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  exact (conversion_retype wfΣ cstep (normal_derivation_typing Σ _ ht)).
Qed.

(** A neutral case that carries its two test forms.  It is the relevant case
    with two substitutions: the declarations are read off the irrelevant-case
    data each side carries rather than off a hypothesis, and the scrutinee
    stands at an irrelevant type, so what its comparison needs of it is the
    normal soundness and not the neutral one.  The tests themselves are
    duplicated data that the congruence does not look at: they only decide
    that neither side took its iota step. *)
Theorem deep_neutral_case_irrel_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) ind npar rel pso ui
    nparams nctx nret nbs nc nl nr :
  args_comparison_sound Σ nparams ->
  context_comparison_sound Σ nctx ->
  DeepTypeContextComparisonAt Σ nret ->
  branches_comparison_sound Σ nbs ->
  DeepNormalContextComparisonAt Σ nc ->
  DeepNeutralContextComparisonAt Σ
    (nfCase ind npar rel pso (normal_instance ui)
       nparams nctx nret nbs nc (nfCons nl (nfCons nr nfNil))).
Proof.
  intros hparS hctxS hretS hbrsS hscrutS Γ Δ t w A B s s' m hm ht hw e.
  destruct (nfCase_eqb_shape e) as [ind2 [npar2 [rel2 [pso2 [ui2 [nparams2
    [nctx2 [nret2 [nbs2 [nc2 [nts2 ->]]]]]]]]]]].
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [e0 eTests].
  apply andb_true_iff in e0 as [e1 eScrut].
  apply andb_true_iff in e1 as [e2 eBrs].
  apply andb_true_iff in e2 as [e3 eRet].
  apply andb_true_iff in e3 as [e4 eCtx].
  apply andb_true_iff in e4 as [e5 eParams].
  apply andb_true_iff in e5 as [e6 eInst].
  apply andb_true_iff in e6 as [e7 eSort].
  apply andb_true_iff in e7 as [e8 eRel].
  apply andb_true_iff in e8 as [eInd eNpar].
  apply eqb_eq in eInd. apply eqb_eq in eNpar. apply eqb_eq in eRel.
  subst ind2 npar2 rel2.
  destruct nts2; cbn [normal_form_eqb] in eTests; try discriminate.
  apply andb_true_iff in eTests as [eL eTests2].
  destruct nts2_2; cbn [normal_form_eqb] in eTests2; try discriminate.
  apply andb_true_iff in eTests2 as [eR eNil].
  destruct nts2_2_2; try discriminate eNil. clear eNil.
  destruct (normal_derivation_neutral_case_irrel_inv ht) as
    [ci [p [c [brs [dL [nIL hLL]]]]]].
  destruct hLL as [-> [eiL [enL [erL [epsL [euL [hlL [hrL [hsideL
    [hbrtL [hargsL [hctxL [hretL [hbrsL hcL]]]]]]]]]]]]]].
  destruct (normal_derivation_neutral_case_irrel_inv hw) as
    [ci2 [p2 [c2 [brs2 [dR [nIR hRR]]]]]].
  destruct hRR as [-> [eiR [enR [erR [epsR [euR [hlR [hrR [hsideR
    [hbrtR [hargsR [hctxR [hretR [hbrsR hcR]]]]]]]]]]]]]].
  destruct ci as [ciI ciN ciR]; destruct ci2 as [ciI2 ciN2 ciR2];
    cbn in eiL, enL, erL, eiR, enR, erR.
  subst ciI ciN ciR ciI2 ciN2 ciR2.
  pose proof dL.(ic_declared) as hdL.
  pose proof dR.(ic_declared) as hdR.
  pose proof hdL as hdLg. pose proof hdR as hdRg.
  unshelve eapply declared_inductive_to_gen in hdLg; tea.
  unshelve eapply declared_inductive_to_gen in hdRg; tea.
  destruct (declared_inductive_inj hdLg hdRg) as [eMd eId].
  rw eMd in hdR hbrsR hretR hctxR hargsR hbrtR hsideR.
  rw eId in hdR hbrsR hretR hctxR hargsR hbrtR hsideR.
  apply normal_instance_injective in euL. subst ui.
  subst ui2 pso pso2.
  pose proof (proj1 (normal_instance_eqb_spec Σ _ _) eInst) as hu.
  pose proof hsideL as hsL. destruct hsL as [_ _ _ _ _ _ _ _ _ _ _ esL].
  pose proof hsideR as hsR. destruct hsR as [_ _ _ _ _ _ _ _ _ _ _ esR].
  subst s s'.
  (* The two sides declare the same inductive, and each carries the equation
     that names its single constructor and its single branch, so the branch
     walks of the two sides run along the same list. *)
  pose proof dL.(ic_one_constructor) as eCtorsL.
  pose proof dR.(ic_one_constructor) as eCtorsR.
  rw eId eCtorsL in eCtorsR. injection eCtorsR as eCd.
  rw -eCd in hbrsR.
  pose proof dL.(ic_one_branch) as eBrL.
  pose proof dR.(ic_one_branch) as eBrR.
  rw -eBrL in hbrsL. rw -eBrR in hbrsR.
  pose proof dL.(ic_scrutinee) as htcL.
  pose proof dR.(ic_scrutinee) as htcR.
  assert (esortC : compare_sort Σ Conv (psort p) (psort p2))
    by (apply normal_sort_eqb_spec; exact eSort).
  assert (esortC' : compare_sort Σ Conv (psort p2) (psort p))
    by (apply normal_sort_eqb_spec; now apply normal_sort_eqb_sym).
  pose proof (hwΓ := typing_wf_local htcL).
  pose proof (htcR' := normal_ctx_bridge_typing wfΣ hm htcR).
  pose proof (hsideR' := case_side_conditions_bridge wfΣ hm hwΓ hsideR).
  pose proof (hbrtR' := case_branch_typing_bridge wfΣ hm hwΓ hbrtR).
  pose proof (hretTL := deep_type_has_type Σ _ _ _ _ hretL).
  pose proof (hretTR := deep_type_has_type Σ _ _ _ _ hretR).
  pose proof (hwLp := typing_wf_local hretTL).
  pose proof (hwRp := typing_wf_local hretTR).
  pose proof (hretTR' := normal_ctx_bridge_typing_app wfΣ hm hwΓ hwRp hretTR).
  pose proof (hpairs := deep_args_sound_pairwise Σ Γ Δ _ _ _ _ nparams nparams2
    hargsL hargsR eParams hparS).
  pose proof (hiL := normal_derivation_typing Σ _ hargsL).
  cbn [normalization_typing] in hiL.
  pose proof (hargs := cumul_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Δ _ _ _
    hm hiL hpairs).
  pose proof hm as hmD. destruct hmD as [Ξ0 [hm0 [he0 hw0]]].
  destruct (deep_context_bridge_ext wfΣ Γ Δ Ξ0 _ _ _ _
    hm0 he0 hw0 hwLp hwRp hctxL hctxR eCtx hctxS) as [Ξ [hmΞ [heΞ hwΞ]]].
  assert (hmPred : normal_ctx_bridge Σ
    (Γ ,,, case_predicate_context ind (ic_mdecl dL) (ic_idecl dL) p)
    (Δ ,,, case_predicate_context ind (ic_mdecl dL) (ic_idecl dL) p2)).
  { exists (Ξ0 ,,, Ξ). split; [exact hmΞ|split; [|exact hwΞ]].
    unfold app_context. apply All2_app; [exact heΞ|exact he0]. }
  pose proof (cret := hretS _ _ (preturn p) (preturn p2) nret2 _ _
    hmPred hretL hretR eRet).
  destruct (context_conversion_wf_local wfΣ (fst hm0) hwΓ hwΞ) as [hwΓΞ hccΞ].
  assert (cconv : conv_ctx Σ
    (Γ ,,, case_predicate_context ind (ic_mdecl dL) (ic_idecl dL) p)
    (Γ ,,, Ξ)).
  { eapply conv_ctx_trans; [exact hwLp|exact hwΞ|exact (fst hmΞ)|].
    apply conv_ctx_sym; [exact hwΓΞ|exact hwΞ|exact hccΞ]. }
  assert (hbcL : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind (ic_mdecl dL) cdecl)) [ic_cdecl dL] brs).
  { rw -eCtorsL. destruct hbrtL as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  assert (hbcR : All2 (fun cdecl br => eq_context_upto_names br.(bcontext)
    (cstr_branch_context ind (ic_mdecl dL) cdecl)) [ic_cdecl dL] brs2).
  { rw -eCtorsL. destruct hbrtR as [_ hall].
    eapply All2i_All2_forget; [exact hall|]. intros i cdecl br hx. exact hx.1. }
  pose proof (cbrs := deep_branches_comparison wfΣ Γ Δ _ (ic_mdecl dL)
    (ic_idecl dL) p p2 [ic_cdecl dL] 0 brs brs2 nbs nbs2
    hm hbrsL hbrsR eBrs hbrsS hbcL hbcR).
  pose proof (cscrut := hscrutS Γ Δ c c2 _ _ nc2 nIL nIR sProp sProp _
    hm hcL hcR eScrut htcL).
  pose proof (cstep := case_comparison_assembled wfΣ hwΓ hdL hretTL hsideL
    hbrtL htcL hretTR' hsideR' hbrtR' htcR' esortC esortC' hu hargs cscrut
    cbrs cret heΞ hwΓΞ
    (conv_ctx_cumul_ctx (conv_ctx_sym hwLp hwΓΞ cconv))
    (conv_ctx_cumul_ctx cconv)).
  exact (conversion_retype wfΣ cstep (normal_derivation_typing Σ _ ht)).
Qed.

(** A block's own context is well formed as soon as one of its definitions
    has a body, and it is the ambient context when the block is empty. *)
Lemma wf_local_fix_context {cf : checker_flags} {Σ : global_env_ext}
    {Γ} {mfix : mfixpoint} :
  wf_local Σ Γ ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_local Σ (Γ ,,, fix_context mfix).
Proof.
  intros hwΓ h. destruct mfix as [|d ds]; [exact hwΓ|].
  depelim h. now eapply lift_typing_wf_local.
Qed.

(** A fixed point's typing supplies the block's own premises, even when the
    last rule in its derivation is a change of type.  This is how the right
    side's premises are read in the LEFT context: the bridge carries a
    typing over, and the typing carries the premises, which the guard
    condition and the fixpoint check are not otherwise transportable along. *)
Lemma typing_fix_block {cf : checker_flags} {Σ : global_env_ext}
    {Γ mfix idx T} :
  typing Σ Γ (tFix mfix idx) T ->
  fix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_fixpoint Σ mfix.
Proof.
  intro h. depind h.
  - refine (_, (_, (_, _))); eassumption.
  - exact IHh1.
Qed.

(** A neutral fixed point.  The two blocks compare definition by definition,
    which is what [cumul_Fix] asks for, and the congruence it builds is then
    carried along the two spines.  The right block's own premises are read
    off its typing once the bridge has carried that typing into the left
    context, since the guard condition and the fixpoint check travel along
    nothing else. *)
Theorem deep_neutral_fix_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) idx nds nargs :
  mfix_comparison_sound Σ nds ->
  spine_comparison_sound Σ nargs ->
  DeepNeutralContextComparisonAt Σ (nfFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B s s' m hm ht hw e.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (normal_derivation_neutral_fix_inv ht) as
    [mfix [decl [args [AL [-> [hnth [htL
      [hgL [htyL [hbodL [hwfL [hmfL hspL]]]]]]]]]]]].
  destruct (normal_derivation_neutral_fix_inv hw) as
    [mfix' [decl' [args' [AR [-> [hnth' [htR
      [hgR [htyR [hbodR [hwfR [hmfR hspR]]]]]]]]]]]].
  pose proof (hwΓ := typing_wf_local htL).
  pose proof (hwΔ := typing_wf_local htR).
  (* the right block's premises, read in the left context *)
  pose proof (hFixR := type_Fix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR).
  pose proof (hFixRΓ := normal_ctx_bridge_typing wfΣ hm hFixR).
  destruct (typing_fix_block hFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ hwfRΓ]]].
  (* the two blocks, definition by definition *)
  pose proof (htypes := deep_mfix_types_comparison wfΣ Γ Δ _ _
    mfix mfix' nds m1 hm hmfL hmfR eDefs hdefsS).
  pose proof (hbridge := normal_ctx_bridge_fix_context wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    htypes).
  pose proof (hblock := deep_mfix_comparison wfΣ Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1
    hm hbridge hmfL hmfR eDefs hdefsS).
  pose proof (cFix := cumul_Fix typing Σ Γ Conv mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hblock).
  (* and the congruence is carried along the two spines *)
  pose proof (hHeadL := type_Fix Σ Γ mfix idx decl
    hwΓ hgL hnth htyL hbodL hwfL).
  pose proof (hHeadR := type_Fix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR).
  pose proof (cSpine := deep_spine_comparison wfΣ Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) AL AR args args'
    (tFix mfix idx) (tFix mfix' idx)
    hm hspL hspR eArgs hargsS hHeadL hHeadR cFix).
  exact (conversion_retype wfΣ cSpine (normal_derivation_typing Σ _ ht)).
Qed.

(** The cofixpoint is the fixed point one layer out: its node is a NORMAL
    form rather than a neutral one, since a cofixpoint applied to a spine is
    a value at its inductive type, so its comparison begins by reducing both
    sides to that value.  Only one rule builds the node, and the neutral rule
    cannot, because no neutral rule produces a cofixpoint form. *)
Lemma deep_normal_whnf_cofix_shape {cf : checker_flags}
    {Σ : global_env_ext} {Γ t A nA s idx nds nargs} :
  deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ mfix decl args T,
    t = mkApps (tCoFix mfix idx) args ×
    nth_error mfix idx = Some decl ×
    cofix_guard Σ Γ mfix ×
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
    wf_cofixpoint Σ mfix ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ decl.(dtype) args nargs T.
Proof.
  intro h. dependent destruction h; try discriminate.
  - injection H; intros; subst.
    exists mfix, decl, args, T.
    refine (eq_refl, (_, (_, (_, (_, (_, (_, _))))))); eassumption.
  - pose proof (normal_derivation_neutral_nf Σ _ h2) as hf.
    discriminate hf.
Qed.

Lemma deep_normal_cofix_certificate {cf : checker_flags}
    {Σ : global_env_ext} {Γ t A nA s idx nds nargs} :
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s ->
  ∑ mfix decl args T TL,
    normal_derivation Σ
      (nj_red_term Γ t (mkApps (tCoFix mfix idx) args) TL s) ×
    nth_error mfix idx = Some decl ×
    typing Σ Γ (mkApps (tCoFix mfix idx) args) TL ×
    cofix_guard Σ Γ mfix ×
    All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
    wf_cofixpoint Σ mfix ×
    deep_mfix Σ Γ (fix_context mfix) mfix nds ×
    deep_spine Σ Γ decl.(dtype) args nargs T.
Proof.
  intro h. unfold deep_normal in h. depelim h; try discriminate.
  destruct (deep_normal_whnf_cofix_shape h3)
    as [mfix [decl [args [T [-> [hnth [hg [hty [hbod [hwf [hmf hsp]]]]]]]]]]].
  exists mfix, decl, args, T, A'.
  refine (h2, (hnth, (normal_derivation_typing Σ _ h3,
    (hg, (hty, (hbod, (hwf, (hmf, hsp)))))))).
Qed.

Lemma typing_cofix_block {cf : checker_flags} {Σ : global_env_ext}
    {Γ mfix idx T} :
  typing Σ Γ (tCoFix mfix idx) T ->
  cofix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_cofixpoint Σ mfix.
Proof.
  intro h. depind h.
  - refine (_, (_, (_, _))); eassumption.
  - exact IHh1.
Qed.

(** A cofixpoint node.  Both sides reduce to a block applied to a spine, the
    two blocks compare definition by definition, and the congruence is
    carried along the two spines, exactly as at a fixed point; the right
    block's own premises are again read off a typing the bridge carries
    over. *)
Theorem deep_normal_cofix_context_comparison {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) idx nds nargs :
  mfix_comparison_sound Σ nds ->
  spine_comparison_sound Σ nargs ->
  DeepNormalContextComparisonAt Σ (nfCoFix idx nds nargs).
Proof.
  intros hdefsS hargsS Γ Δ t w A B m nA mA s s' T hm ht hw e hT.
  destruct m; cbn [normal_form_eqb] in e; try discriminate.
  apply andb_true_iff in e as [e0 eArgs].
  apply andb_true_iff in e0 as [eIdx eDefs].
  apply eqb_eq in eIdx. subst index.
  destruct (deep_normal_cofix_certificate ht) as
    [mfix [decl [args [TS [TL [hrL [hnth [htL
      [hgL [htyL [hbodL [hwfL [hmfL hspL]]]]]]]]]]]]].
  destruct (deep_normal_cofix_certificate hw) as
    [mfix' [decl' [args' [TS' [TR [hrR [hnth' [htR
      [hgR [htyR [hbodR [hwfR [hmfR hspR]]]]]]]]]]]]].
  pose proof (hwΓ := typing_wf_local htL).
  pose proof (hwΔ := typing_wf_local htR).
  pose proof (hCoFixR := type_CoFix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR).
  pose proof (hCoFixRΓ := normal_ctx_bridge_typing wfΣ hm hCoFixR).
  destruct (typing_cofix_block hCoFixRΓ) as [hgRΓ [htyRΓ [hbodRΓ hwfRΓ]]].
  pose proof (htypes := deep_mfix_types_comparison wfΣ Γ Δ _ _
    mfix mfix' nds m1 hm hmfL hmfR eDefs hdefsS).
  pose proof (hbridge := normal_ctx_bridge_fix_context wfΣ Γ Δ mfix mfix' hm
    (wf_local_fix_context hwΓ hbodL) (wf_local_fix_context hwΔ hbodR)
    htypes).
  pose proof (hblock := deep_mfix_comparison wfΣ Γ Δ
    (fix_context mfix) (fix_context mfix') mfix mfix' nds m1
    hm hbridge hmfL hmfR eDefs hdefsS).
  pose proof (cCoFix := cumul_CoFix typing Σ Γ Conv mfix mfix' idx decl
    hnth hwΓ hgL hgRΓ htyL hbodL htyRΓ hbodRΓ hwfL hwfRΓ hblock).
  pose proof (hHeadL := type_CoFix Σ Γ mfix idx decl
    hwΓ hgL hnth htyL hbodL hwfL).
  pose proof (hHeadR := type_CoFix Σ Δ mfix' idx decl'
    hwΔ hgR hnth' htyR hbodR hwfR).
  pose proof (cSpine := deep_spine_comparison wfΣ Γ Δ nargs m2
    decl.(dtype) decl'.(dtype) TS TS' args args'
    (tCoFix mfix idx) (tCoFix mfix' idx)
    hm hspL hspR eArgs hargsS hHeadL hHeadR cCoFix).
  exact (deep_normal_context_conversion_of_reducts wfΣ Γ Δ t w
    (mkApps (tCoFix mfix idx) args) (mkApps (tCoFix mfix' idx) args')
    TL TR T s s' hm hrL hrR (conversion_retype wfΣ cSpine htL) hT).
Qed.

(** The forms that may stand where a type is compared: the neutral ones, and
    the sorts, products and inductives. *)
Definition type_form_nf (n : normal_form) : bool :=
  match n with
  | nfSort _ | nfProd _ _ _ _ _ | nfInd _ _ _ => true
  | _ => neutral_nf n
  end.

(** The forms whose comparison is sound in bridged contexts and at unrelated
    types.  A component is only required to be compared soundly in its own
    right, so nested applications, abstractions, products, inductives,
    constructors, proofs and atoms are all covered; the head of an application
    is kept neutral by its own side condition. *)
Inductive sound_form {cf : checker_flags} (Σ : global_env_ext)
    : normal_form -> Type :=
| sf_atom n atom : normal_atom n = Some atom -> sound_form Σ n
| sf_proof p : DeepTypeContextComparisonAt Σ p -> sound_form Σ (nfProof p)
| sf_app r sa sb head dom cod arg :
    neutral_nf head = true -> sound_form Σ head ->
    DeepTypeContextComparisonAt Σ dom ->
    DeepTypeContextComparisonAt Σ cod ->
    sound_form Σ arg ->
    sound_form Σ (nfApp r sa sb head dom cod arg)
| sf_lambda r sa sb dom cod body :
    DeepTypeContextComparisonAt Σ dom ->
    DeepTypeContextComparisonAt Σ cod ->
    sound_form Σ body ->
    sound_form Σ (nfLambda r sa sb dom cod body)
| sf_prod r sa sb dom cod :
    DeepTypeContextComparisonAt Σ dom ->
    DeepTypeContextComparisonAt Σ cod ->
    sound_form Σ (nfProd r sa sb dom cod)
| sf_ind i u args : args_comparison_sound Σ args ->
    sound_form Σ (nfInd i (normal_instance u) args)
| sf_construct i k u args : k <> 0 -> args_comparison_sound Σ args ->
    sound_form Σ (nfConstruct i k (normal_instance u) args)
| sf_proj p u params sp scrutinee :
    args_comparison_sound Σ params ->
    neutral_nf scrutinee = true -> sound_form Σ scrutinee ->
    sound_form Σ (nfProj p (normal_instance u) params sp scrutinee)
(* A case carries the declaration it eliminates and its relevance, because
   the walk that reaches a neutral case is the one the relevant rule builds:
   the rule for an inductive without constructors normalizes its scrutinee as
   a normal form at an irrelevant type, not as a neutral one, and so is
   sound for a different reason. *)
| sf_case ind npar r pso u nparams nctx nret nbs nc md id :
    declared_inductive Σ ind md id ->
    id.(ind_relevance) = Relevant ->
    args_comparison_sound Σ nparams ->
    context_comparison_sound Σ nctx ->
    DeepTypeContextComparisonAt Σ nret ->
    branches_comparison_sound Σ nbs ->
    neutral_nf nc = true -> sound_form Σ nc ->
    sound_form Σ (nfCase ind npar r pso (normal_instance u)
      nparams nctx nret nbs nc nfNil)
(* The rule for an inductive without constructors.  Its scrutinee is a proof,
   so what its comparison needs of it is the normal soundness and not the
   neutral one, and there are no branches to compare. *)
| sf_case_empty ind npar r pso u nparams nctx nret nc md id :
    declared_inductive Σ ind md id ->
    id.(ind_relevance) = Irrelevant ->
    args_comparison_sound Σ nparams ->
    context_comparison_sound Σ nctx ->
    DeepTypeContextComparisonAt Σ nret ->
    sound_form Σ nc ->
    sound_form Σ (nfCase ind npar r pso (normal_instance u)
      nparams nctx nret nfNil nc nfNil)
(* The rule for an irrelevant singleton elimination, whose node keeps the two
   type forms its guard compared.  Nothing is asked of those two, since the
   congruence does not look at them: they only record that neither side took
   its iota step.  The scrutinee stands at an irrelevant type, as in the rule
   above, so it is the normal soundness that its comparison needs; the single
   branch is compared like any other.  No declaration hypothesis is needed
   because the node's own derivation carries one on each side. *)
| sf_case_irrel ind npar r pso u nparams nctx nret nbs nc nl nr :
    args_comparison_sound Σ nparams ->
    context_comparison_sound Σ nctx ->
    DeepTypeContextComparisonAt Σ nret ->
    branches_comparison_sound Σ nbs ->
    sound_form Σ nc ->
    sound_form Σ (nfCase ind npar r pso (normal_instance u)
      nparams nctx nret nbs nc (nfCons nl (nfCons nr nfNil)))
(* A fixed point stuck on its recursive argument.  Its block and its spine
   carry the comparisons of their own components, as a case's parameters and
   branches do; the head of the spine is the block itself, so unlike an
   application there is no neutral side condition to impose. *)
| sf_fix idx nds nargs :
    mfix_comparison_sound Σ nds ->
    spine_comparison_sound Σ nargs ->
    sound_form Σ (nfFix idx nds nargs)
(* A cofixpoint applied to a spine.  It asks for the same two things as a
   fixed point; it is a value at its inductive type rather than a neutral
   form, which is why its comparison reduces both sides first. *)
| sf_cofix idx nds nargs :
    mfix_comparison_sound Σ nds ->
    spine_comparison_sound Σ nargs ->
    sound_form Σ (nfCoFix idx nds nargs).

(** The three conclusions are proved together because the application step
    needs the neutral comparison of the head and the normal comparison of the
    argument at the same time, and a component in type position needs the type
    comparison of a form the same induction establishes. *)
Theorem sound_form_context_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) n (h : sound_form Σ n) :
  (neutral_nf n = true -> DeepNeutralContextComparisonAt Σ n) ×
  DeepNormalContextComparisonAt Σ n ×
  (type_form_nf n = true -> DeepTypeContextComparisonAt Σ n).
Proof.
  induction h as [n atom eAtom|p hp|r sa sb head dom cod arg hneu hHead IHhead
    hDom hCod hArg IHarg|r sa sb dom cod body hDom hCod hBody IHbody
    |r sa sb dom cod hDom hCod|i u args hargs|i k u args hk hargs
    |p u params spj scrut hparams hneu hScrut IHscrut
    |cind cnpar cr cpso cu cnparams cnctx cnret cnbs cnc cmd cid
     hdc hrelc hparamsc hctxc hretc hbrsc hneuc hScrutc IHscrutc
    |eind enpar er epso eu enparams enctx enret enc emd eid
     hde hrele hparamse hctxe hrete hScrute IHscrute
    |iind inpar ir ipso iu inparams inctx inret inbs inc inl inr
     hparamsi hctxi hreti hbrsi hScruti IHscruti
    |fidx fnds fnargs hdefsf hargsf
    |cfidx cfnds cfnargs hdefscf hargscf].
  - split; [|split].
    + intro hneu.
      destruct n; cbn [normal_atom neutral_nf] in eAtom, hneu; try discriminate.
      * exact (deep_neutral_rel_context_comparison wfΣ index).
      * destruct (read_normal_instance n) as [u|] eqn:eu;
          cbn in eAtom; try discriminate.
        apply read_normal_instance_decode in eu. subst n.
        exact (deep_neutral_const_context_comparison wfΣ name u).
    + intros Γ Δ t w A B m nA mA sa sb T hm ht hw eq hT.
      exact (deep_normal_atomic_context_retype wfΣ Γ Δ t w A B n m nA mA
        sa sb T hm ht hw eq (existT _ atom eAtom) hT).
    + intros _ Γ Δ A B m S S' hm hA hB eq.
      exact (deep_type_atomic_context_comparison_sound wfΣ Γ Δ A B n m S S'
        hm hA hB eq (existT _ atom eAtom)).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_proof_context_comparison wfΣ p hp).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfApp r sa sb head dom cod arg)).
    { exact (deep_neutral_app_context_comparison_step wfΣ
        r sa sb head dom cod arg hDom hCod (IHhead.1 hneu) IHarg.2.1). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfApp r sa sb head dom cod arg) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_context_sound wfΣ
        (nfApp r sa sb head dom cod arg) eq_refl hNeutral).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_lambda_context_comparison_step wfΣ
        r sa sb dom cod body hDom hCod IHbody.2.1).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_product_context_comparison wfΣ
        r sa sb dom cod hDom hCod).
    + intros _.
      exact (deep_type_product_context_comparison wfΣ
        r sa sb dom cod hDom hCod).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_ind_args_context_comparison wfΣ i u args hargs).
    + intros _.
      exact (deep_type_ind_args_context_comparison wfΣ i u args hargs).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_construct_positive_context_comparison wfΣ
        i k u args hk hargs).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfProj p (normal_instance u) params spj scrut)).
    { exact (deep_neutral_proj_context_comparison wfΣ p u params spj scrut
        hparams (IHscrut.1 hneu)). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfProj p (normal_instance u) params spj scrut) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_context_sound wfΣ
        (nfProj p (normal_instance u) params spj scrut) eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfCase cind cnpar cr cpso (normal_instance cu)
         cnparams cnctx cnret cnbs cnc nfNil)).
    { exact (deep_neutral_case_context_comparison wfΣ cind cnpar cr cpso cu
        cnparams cnctx cnret cnbs cnc cmd cid hdc hrelc hparamsc hctxc hretc
        hbrsc (IHscrutc.1 hneuc)). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfCase cind cnpar cr cpso (normal_instance cu)
           cnparams cnctx cnret cnbs cnc nfNil) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_context_sound wfΣ
        (nfCase cind cnpar cr cpso (normal_instance cu)
           cnparams cnctx cnret cnbs cnc nfNil) eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfCase eind enpar er epso (normal_instance eu)
         enparams enctx enret nfNil enc nfNil)).
    { exact (deep_neutral_case_empty_context_comparison wfΣ eind enpar er epso
        eu enparams enctx enret enc emd eid hde hrele hparamse hctxe hrete
        IHscrute.2.1). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfCase eind enpar er epso (normal_instance eu)
           enparams enctx enret nfNil enc nfNil) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_context_sound wfΣ
        (nfCase eind enpar er epso (normal_instance eu)
           enparams enctx enret nfNil enc nfNil) eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfCase iind inpar ir ipso (normal_instance iu)
         inparams inctx inret inbs inc (nfCons inl (nfCons inr nfNil)))).
    { exact (deep_neutral_case_irrel_context_comparison wfΣ iind inpar ir ipso
        iu inparams inctx inret inbs inc inl inr
        hparamsi hctxi hreti hbrsi IHscruti.2.1). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfCase iind inpar ir ipso (normal_instance iu)
           inparams inctx inret inbs inc (nfCons inl (nfCons inr nfNil)))
        eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_context_sound wfΣ
        (nfCase iind inpar ir ipso (normal_instance iu)
           inparams inctx inret inbs inc (nfCons inl (nfCons inr nfNil)))
        eq_refl hNeutral).
  - assert (hNeutral : DeepNeutralContextComparisonAt Σ
      (nfFix fidx fnds fnargs)).
    { exact (deep_neutral_fix_context_comparison wfΣ fidx fnds fnargs
        hdefsf hargsf). }
    split; [intros _; exact hNeutral|split].
    + exact (deep_normal_of_neutral_context_sound wfΣ
        (nfFix fidx fnds fnargs) eq_refl hNeutral).
    + intros _.
      exact (deep_type_of_neutral_context_sound wfΣ
        (nfFix fidx fnds fnargs) eq_refl hNeutral).
  - split; [|split].
    + intro hneu. cbn [neutral_nf] in hneu. discriminate hneu.
    + exact (deep_normal_cofix_context_comparison wfΣ cfidx cfnds cfnargs
        hdefscf hargscf).
    + intro hneu. cbn [type_form_nf neutral_nf] in hneu. discriminate hneu.
Qed.

Theorem deep_normal_app_comparison_step
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A r r' sa sa' sb sb' nf mf nDom mDom nCod mCod
      nArg mArg nA mA s s' :
  DeepTypeContextComparisonAt Σ nDom ->
  DeepTypeContextComparisonAt Σ nCod ->
  DeepNeutralContextComparisonAt Σ nf ->
  DeepNormalContextComparisonAt Σ nArg ->
  deep_normal Σ Γ t (nfApp r sa sb nf nDom nCod nArg) A nA s ->
  deep_normal Σ Γ u (nfApp r' sa' sb' mf mDom mCod mArg) A mA s' ->
  normal_form_eqb Σ (nfApp r sa sb nf nDom nCod nArg)
    (nfApp r' sa' sb' mf mDom mCod mArg) = true ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros hDomain hCodomain hFunction hArgument ht hu e.
  eapply (deep_normal_neutral_comparison_lift wfΣ Γ t u A
    (nfApp r sa sb nf nDom nCod nArg)
    (nfApp r' sa' sb' mf mDom mCod mArg)
    nA mA s s' ht hu); [reflexivity|reflexivity|exact e|].
  intros t' u' TL AL AR nAL nAR sAL sAR hL hR hAL hAR htTL e'.
  pose proof (normal_neutral_app_comparison_step wfΣ Γ Γ t' u'
    r r' sa sa' sb sb' nf mf nDom mDom nCod mCod nArg mArg
    AL AR sAL sAR hDomain hCodomain hFunction hArgument
    (normal_ctx_bridge_refl (typing_wf_local htTL)) hL hR e') as cApp.
  exact (conversion_along_cumul_path Γ Conv t' u' AL TL
    (typing_unique_path wfΣ Γ t' AL TL
      (normal_derivation_typing Σ _ hL) htTL) cApp).
Qed.

Theorem deep_normal_whnf_lambda_proof_body_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ f g TL TR nTL nTR S S' r r' sa sb sa' sb'
      nDom nCod p mDom mCod q :
  deep_normal_whnf Σ Γ f (nfLambda r sa sb nDom nCod (nfProof p)) TL nTL S ->
  deep_normal_whnf Σ Γ g (nfLambda r' sa' sb' mDom mCod (nfProof q)) TR nTR S' ->
  normal_form_eqb Σ (nfLambda r sa sb nDom nCod (nfProof p))
    (nfLambda r' sa' sb' mDom mCod (nfProof q)) = true ->
  structural_type_form Σ nDom -> structural_type_form Σ nCod ->
  cumulSpec0 typing Σ Γ Conv f g TL.
Proof.
  intros hl hr e hDomFrag hCodFrag.
  destruct (deep_normal_whnf_lambda_inv Σ Γ f TL nTL S
    r sa sb nDom nCod (nfProof p) hl)
    as [na [Dom [Cod [eTL [eNL [er [tf [tPi [eS
      [hDom [hCod hBody]]]]]]]]]]].
  destruct (deep_normal_whnf_lambda_inv Σ Γ g TR nTR S'
    r' sa' sb' mDom mCod (nfProof q) hr)
    as [na' [Dom' [Cod' [eTR [eNR [er' [tg [tPi'
      [eS' [hDom' [hCod' hBody']]]]]]]]]]].
  subst TL TR nTL nTR r r'.
  cbn [normal_form_eqb] in e.
  apply andb_true_iff in e as [ePi _].
  pose proof (typing_wf_local tPi) as hwΓ.
  pose proof (typing_wf_local (deep_type_has_type Σ
    (Γ ,, vass na sa Dom) Cod nCod sb hCod)) as hwCod.
  pose proof (All_local_env_tip hwCod).2 as hj.
  assert (eProd : normal_form_eqb Σ
    (nfProd na.(binder_relevance) sa sb nDom nCod)
    (nfProd na'.(binder_relevance) sa' sb' mDom mCod) = true)
    by exact ePi.
  pose proof (deep_type_product_whnf_structural_components_sound wfΣ
    Γ Γ (tProd na sa sb Dom Cod) (tProd na' sa' sb' Dom' Cod')
    na.(binder_relevance) na'.(binder_relevance)
    sa sb sa' sb' nDom nCod mDom mCod S S'
    (normal_ctx_bridge_refl hwΓ)
    (dn_type_prod Σ Γ na sa sb Dom Cod S nDom nCod tPi eS hDom hCod)
    (dn_type_prod Σ Γ na' sa' sb' Dom' Cod' S' mDom mCod
      tPi' eS' hDom' hCod') eProd hDomFrag hCodFrag) as cPi.
  assert (tgLeft : typing Σ Γ g (tProd na sa sb Dom Cod)).
  { eapply type_Cumul; [exact tg|exact tPi|now apply cumul_Sym]. }
  destruct (normal_derivation_proof_sound Σ _ hBody p eq_refl)
    as [tBody irrCod].
  pose proof (normal_eta_body_typing wfΣ Γ na sa sb Dom Cod nCod g
    hCod tgLeft) as tBodyG.
  assert (cBody : cumulSpec0 typing Σ (Γ ,, vass na sa Dom) Conv
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 f) (tRel 0))
    (tApp na sa sb (lift0 1 Dom) (lift 1 1 Cod) (lift0 1 g) (tRel 0)) Cod)
    by now apply cumul_PI.
  eapply cumul_η_fun; [exact hj|exact (deep_type_has_type Σ _ _ _ _ hCod)|
    exact tf|exact tgLeft|exact cBody].
Qed.

Theorem deep_normal_lambda_proof_body_sound
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ f g A nA mA S S' r r' sa sb sa' sb'
      nDom nCod p mDom mCod q :
  deep_normal Σ Γ f (nfLambda r sa sb nDom nCod (nfProof p)) A nA S ->
  deep_normal Σ Γ g (nfLambda r' sa' sb' mDom mCod (nfProof q)) A mA S' ->
  normal_form_eqb Σ (nfLambda r sa sb nDom nCod (nfProof p))
    (nfLambda r' sa' sb' mDom mCod (nfProof q)) = true ->
  structural_type_form Σ nDom -> structural_type_form Σ nCod ->
  cumulSpec0 typing Σ Γ Conv f g A.
Proof.
  intros hf hg e hDomFrag hCodFrag.
  destruct (deep_normal_lambda_reduction_certificate Σ Γ f A nA S
    r sa sb nDom nCod (nfProof p) hf) as [f' [TL [hrF hF]]].
  destruct (deep_normal_lambda_reduction_certificate Σ Γ g A mA S'
    r' sa' sb' mDom mCod (nfProof q) hg) as [g' [TR [hrG hG]]].
  pose proof (deep_normal_whnf_lambda_proof_body_sound wfΣ
    Γ f' g' TL TR nA mA S S' r r' sa sb sa' sb'
    nDom nCod p mDom mCod q hF hG e hDomFrag hCodFrag) as cMid.
  destruct (normal_derivation_atom_sound wfΣ _ hrF) as [tfT cF].
  destruct (normal_derivation_atom_sound wfΣ _ hrG) as [tgT cG].
  pose proof (normal_derivation_typing Σ _ hf) as tfA.
  pose proof (normal_derivation_typing Σ _ hg) as tgA.
  pose proof (conversion_along_cumul_path Γ Conv f g' TL A
    (typing_unique_path wfΣ Γ f _ _ tfT tfA)
    (cumul_Trans typing Σ Γ Conv f f' g' TL
      (typing_closed_context tfT) cF cMid)) as cToRight.
  pose proof (conversion_along_cumul_path Γ Conv g g' TR A
    (typing_unique_path wfΣ Γ g _ _ tgT tgA) cG) as cGRight.
  eapply cumul_Trans; [exact (typing_closed_context tfA)|exact cToRight|].
  now apply cumul_Sym.
Qed.

(** Spines all of whose components are in the fragment.  This is the syntactic
    way to meet [args_comparison_sound], which only asks for the comparison
    soundness of each component. *)
Fixpoint sound_arg_forms {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  match n with
  | nfNil => unit
  | nfCons head tail => sound_form Σ head × sound_arg_forms Σ tail
  | _ => Empty_set
  end.

Lemma sound_args_comparison_sound {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) n :
  sound_arg_forms Σ n -> args_comparison_sound Σ n.
Proof.
  induction n; intro h; cbn [sound_arg_forms] in h;
    try solve [destruct h]; cbn [args_comparison_sound]; [exact tt|].
  destruct h as [hhead htail].
  exact ((sound_form_context_sound wfΣ _ hhead).2.1, IHn2 htail).
Qed.

(** The fragment of normal forms whose comparison is known to be sound.  The
    application and abstraction cases delegate to [sound_form], so a body or an
    argument may be any form of that fragment rather than an atom. *)
Inductive normal_sound_fragment {cf : checker_flags} (Σ : global_env_ext)
    : normal_form -> Type :=
| nsf_sound n : sound_form Σ n -> normal_sound_fragment Σ n
| nsf_proof p : normal_sound_fragment Σ (nfProof p)
| nsf_lambda_proof r sa sb dom cod p :
    structural_type_form Σ dom -> structural_type_form Σ cod ->
    normal_sound_fragment Σ (nfLambda r sa sb dom cod (nfProof p)).

Theorem deep_normal_comparison_sound_fragment
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  normal_sound_fragment Σ n ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu e hf.
  destruct hf as [n hs|p|r sa sb dom cod p hDom hCod].
  - pose proof (normal_derivation_typing Σ _ ht) as htA.
    exact ((sound_form_context_sound wfΣ n hs).2.1 Γ Γ t u A A m nA mA s s' A
      (normal_ctx_bridge_refl (typing_wf_local htA)) ht hu e htA).
  - destruct m; cbn [normal_form_eqb] in e; try discriminate.
    exact (deep_normal_proof_comparison_sound Σ Γ t u A nA mA p m s s' ht hu).
  - destruct m; cbn [normal_form_eqb] in e; try discriminate.
    destruct m3; cbn [normal_form_eqb] in e;
      try solve [rw andb_false_r in e; discriminate e].
    eapply (deep_normal_lambda_proof_body_sound wfΣ);
      [exact ht|exact hu|exact e|exact hDom|exact hCod].
Qed.

Definition normal_sound_fragment_in {cf : checker_flags}
    (Σ : global_env_ext) (n : normal_form) : Type :=
  normal_sound_fragment Σ n +
  (∑ i k u args md id cd,
    n = nfConstruct i k (normal_instance u) args ×
    declared_constructor Σ (i, k) md id cd ×
    eta_record id = false × args_comparison_sound Σ args).

Theorem deep_normal_comparison_sound_fragment_in
    {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
    Γ t u A n m nA mA s s' :
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Γ u m A mA s' ->
  normal_form_eqb Σ n m = true ->
  normal_sound_fragment_in Σ n ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  intros ht hu e [hf|hf].
  - exact (deep_normal_comparison_sound_fragment wfΣ
      Γ t u A n m nA mA s s' ht hu e hf).
  - destruct hf as [i [k [v [args [md [id [cd [-> [hd [hp hat]]]]]]]]]].
    destruct m; cbn [normal_form_eqb] in e; try discriminate.
    pose proof e as eCopy.
    apply andb_true_iff in eCopy as [e0 eArgs].
    apply andb_true_iff in e0 as [e1 eInst].
    apply andb_true_iff in e1 as [ei ek].
    apply eqb_eq in ei. apply Nat.eqb_eq in ek. subst.
    destruct (normal_instance_eqb_shape Σ v _ eInst) as [v' ->].
    eapply (deep_normal_construct_nonrecord_args_sound wfΣ);
      [exact hd|exact hp|exact ht|exact hu|exact e|exact hat].
Qed.
