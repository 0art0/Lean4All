(* Distributed under the terms of the MIT license. *)
(** Fields and indices of the constructors of a movable block, read through
    the lifts of the declared types (TO_REVIEW notes 154.4 and 156). *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalForms PCUICNormalFormEquality
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping PCUICErasedMovable
  PCUICProductChains PCUICIndCommutation PCUICIndMovable PCUICErasedRaise PCUICErasedArgsChain PCUICErasedEntryChain PCUICTowerNormal PCUICFieldRetyping.
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICLiftTower.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICCtxInst PCUICContextSubst
  PCUICAnnotatedBeta PCUICUnivSubst PCUICLiftSubst.
From Stdlib Require Import Lia.
From MetaRocq.PCUIC Require PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICCaseInstantiation.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Import TypingCertificates.
Local Open Scope type_scope.

Section ErasedFieldRetyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} (wfΣ : wf Σ)
        (hNorm : TypingCertificates.DeepNormalizationIn Σ)
        (hInj : DeepTypeCtorInjStatement Σ).

Local Notation conv Γ t u A := (convSpec0 typing Σ Γ t u A).

(** A variable or a node of an inductive type: what the type of an index or
    of the argument of an arity field is, up to lifts, in a context where
    the parameters are variables. *)
Definition atom (X : term) : bool :=
  match X with tRel _ | tInd _ _ _ => true | _ => false end.

(** A sort or a product is not related by a chain to a variable or to a
    node of an inductive type. *)
Lemma chain_former_atom_absurd {Γ W X s0} :
  (match W with tSort _ | tProd _ _ _ _ _ => True | _ => False end) ->
  typing Σ Γ W (tSort s0) -> atom X = true -> whnf Σ Γ X -> Chain Σ Γ W X -> False.
Proof.
  intros hW h hX wX ch.
  assert (wW : whnf Σ Γ W).
  { destruct W; try contradiction; [apply dn_whnf_sort|apply dn_whnf_prod]. }
  pose proof (chain_lagree wfΣ hNorm hInj h wW wX ch) as la.
  depelim la.
  - discriminate hX.
  - destruct T; try contradiction; [|discriminate].
    destruct U; try discriminate hX; cbn [lift_core] in c.
    all: pose proof (hInj _ _ _ _ _ _ wW wX (conv_typing wfΣ _ _ _ _ c).1
           (conv_typing wfΣ _ _ _ _ c).2 c) as ag.
    all: depelim ag.
    all: try solve [exfalso; eapply deep_whne_not_sort; eassumption].
    all: depelim l.
  - destruct T; try contradiction; discriminate.
Qed.

(** A term whose erasure the closed clause accepts, at a type related to a
    variable or to a node of an inductive type, carries no lift: it is its
    own erasure (TO_REVIEW note 154.4). *)
Lemma no_lift_at_atom {Γ t T X k} :
  typing Σ Γ t T -> Chain Σ Γ T X -> atom X = true -> whnf Σ Γ X ->
  first_order k (ea t) = true -> ea t = t.
Proof.
  intros h ch hX wX hfo.
  destruct t; try solve [cbn in hfo |- *; first [discriminate hfo | reflexivity]].
  all: try solve [cbn in hfo |- *; destruct args; [reflexivity|discriminate hfo]].
  - exfalso. destruct (inversion_tUp h) as [hA [ws hle]].
    assert (h' : typing Σ Γ (tUp s s' t) (tSort s')) by (constructor; assumption).
    pose proof (typing_unique wfΣ _ _ _ _ h' h) as ch0.
    refine (chain_former_atom_absurd (W := tSort s') I _ hX wX (chain_trans ch0 ch)).
    constructor; [exact (typing_wf_local h)|exact ws].
  - exfalso.
    destruct (PCUICAlphaAdmissible.inversion_tUpA h)
      as (na & sA & sB & A & B & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
    subst t1.
    pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant h) hws hle hU) as h2.
    pose proof (typing_unique wfΣ _ _ _ _ h2 h) as ch0. cbn [PCUICAst.arity_up] in ch0, hU.
    exact (chain_former_atom_absurd (W := tProd _ _ _ _ _) I hU hX wX (chain_trans ch0 ch)).
Qed.

(** The head of an arity field under its arity lifts. *)
Fixpoint upA_core (f : term) : term :=
  match f with tUpA _ _ g => upA_core g | _ => f end.

(** An application of a head under arity lifts, when it is a type, is related
    by a chain to the application of the core of the head: each lift leaves
    the application by [conv_upA_beta] and is then lowered (TO_REVIEW note
    156.4). *)
Lemma app_upA_chain f : forall Γ σ k u na a b A B x S,
  typing Σ Γ (tApp na a b A B (subst σ k f@[u]) x) (tSort S) ->
  ∑ na' a' b' A' B' S',
    typing Σ Γ (tApp na' a' b' A' B' (subst σ k (upA_core f)@[u]) x) (tSort S') ×
    Chain Σ Γ (tApp na a b A B (subst σ k f@[u]) x)
      (tApp na' a' b' A' B' (subst σ k (upA_core f)@[u]) x).
Proof.
  induction f; intros Γ σ k0 w na0 a0 b0 A0 B0 x S0 h.
  all: try solve [exists na0, a0, b0, A0, B0, S0; split; [exact h|apply chain_nil]].
  cbn in h |- *. fold (upA_core f2).
  destruct (inversion_App_parts h) as [hjA [hB [hf hx]]].
  destruct (PCUICAlphaAdmissible.inversion_tUpA hf)
    as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
  rewrite e in h, hf, hg, hT, hU |- *.
  pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant hf) hws hle hU) as h2.
  pose proof (typing_unique wfΣ _ _ _ _ h2 hf) as ch0. cbn [PCUICAst.arity_up] in ch0, hU.
  destruct (chain_product_collapse wfΣ hNorm hInj hU ch0) as [chA chB].
  pose proof (chain_retype wfΣ (chain_sym chA) hx) as hx1.
  pose proof (type_App _ _ _ _ _ _ _ _ _ hjA hB hf hx) as happ.
  pose proof (typing_unique wfΣ _ _ _ _ happ h) as chS.
  pose proof (chB x hx1) as chBx.
  destruct (PCUICAlphaAdmissible.inversion_tProd hT) as [hjA1 hB1].
  destruct B1; cbn in hc; try discriminate hc.
  - injection hc as hc. subst s1. cbn in chBx.
    pose proof (type_App _ _ _ _ _ _ _ _ _ hjA1 hB1 hg hx1) as happ1. cbn in happ1.
    pose proof (type_Up _ _ _ _ _ happ1 hws hle) as hup.
    pose proof (chain_retype wfΣ chBx hup) as hup'.
    pose proof (conv_upA_beta typing Σ Γ na0 a0 b0 A0 B0 na1 sA1 sB1 A1 (tSort u) u _ _ x
      hjA hB hx eq_refl hf hup') as c.
    cbn [up_at subst1 subst] in c.
    pose proof (conversion_retype wfΣ c h) as c'.
    destruct (IHf2 Γ σ k0 w _ _ _ _ _ x _ happ1) as (nb & ab & bb & Ab & Bb & Sb & hty & chg).
    exists nb, ab, bb, Ab, Bb, Sb. split; [exact hty|].
    exact (chain_trans (chain_of_conv c') (chain_lower happ1 hws hle chg)).
  - exfalso.
    destruct (annotated_typing_boundary happ) as [sx hsx].
    destruct (chain_target_sorted wfΣ (chain_sym chBx) _ hsx) as [sp hsp].
    cbn in hsp, chBx.
    exact (chain_prod_sort_absurd wfΣ hNorm hInj hsp (chain_trans chBx chS)).
Qed.

(** ** The chain between the two readings of a field type *)

(** A declared type whose erasure is accepted as closed is a tower of lifts
    over that erasure. *)
Lemma core_first_order {Γ σ k0 u S ty k} :
  typing Σ Γ (subst σ k0 ty@[u]) (tSort S) ->
  first_order k (ea ty) = true -> up_core ty = ea ty.
Proof.
  intros h. rewrite -ea_up_core.
  destruct (up_core ty) eqn:E.
  all: try solve [exfalso; exact (up_core_not_up _ _ _ _ E)].
  all: try solve [exfalso; exact (core_not_upA wfΣ hNorm hInj h _ _ _ E)].
  all: cbn; try discriminate; try reflexivity.
  all: match goal with |- context [map ea ?l] => destruct l end; cbn; try discriminate; reflexivity.
Qed.

Lemma first_order_subst_eq e : forall (fs ps ps' : list term) u u',
  first_order #|fs| e = true -> subst0 (fs ++ ps) e@[u] = subst0 (fs ++ ps') e@[u'].
Proof.
  intros fs ps ps' u u' h.
  rewrite (first_order_subst_instance u _ _ h) (first_order_subst_instance u' _ _ h).
  destruct e; try discriminate h; cbn in h.
  - apply Nat.ltb_lt in h.
    rewrite (subst0_rel_nth (fs ++ ps) n (nth n fs (tRel 0))).
    { rewrite nth_error_app_lt; [exact h|]. apply nth_error_nth'. exact h. }
    rewrite (subst0_rel_nth (fs ++ ps') n (nth n fs (tRel 0))).
    { rewrite nth_error_app_lt; [exact h|]. apply nth_error_nth'. exact h. }
    reflexivity.
  - destruct args; [reflexivity|discriminate h].
  - destruct args; [reflexivity|discriminate h].
Qed.

(** From a chain between the cores to a chain between the two types. *)
Lemma field_chain_of_core {Γ ty} {σ σ' : list term} {u u' S S'} :
  typing Σ Γ (subst0 σ ty@[u]) (tSort S) ->
  typing Σ Γ (subst0 σ' ty@[u']) (tSort S') ->
  Chain Σ Γ (subst0 σ (up_core ty)@[u]) (subst0 σ' (up_core ty)@[u']) ->
  Chain Σ Γ (subst0 σ ty@[u]) (subst0 σ' ty@[u']).
Proof.
  intros h h' ch.
  exact (chain_trans (along_chain_to ty _ _ _ _ _ h)
    (chain_trans ch (along_chain_from ty _ _ _ _ _ h'))).
Qed.

Lemma field_chain_atom {Γ ty} {fs ps ps' : list term} {u u' S S'} :
  typing Σ Γ (subst0 (fs ++ ps) ty@[u]) (tSort S) ->
  typing Σ Γ (subst0 (fs ++ ps') ty@[u']) (tSort S') ->
  first_order #|fs| (ea ty) = true ->
  Chain Σ Γ (subst0 (fs ++ ps) ty@[u]) (subst0 (fs ++ ps') ty@[u']).
Proof.
  intros h h' hfo. apply (field_chain_of_core h h').
  rewrite (core_first_order h hfo) (first_order_subst_eq _ fs ps ps' u u' hfo).
  apply chain_nil.
Qed.

(** The same for a closed field type, which may also be a closed constant. *)
Lemma core_field_atom {Γ σ k0 u S ty k} :
  typing Σ Γ (subst σ k0 ty@[u]) (tSort S) ->
  field_atom k (ea ty) = true -> up_core ty = ea ty.
Proof.
  intros h hf. unfold field_atom in hf. apply orb_true_iff in hf as [hf|hf].
  - exact (core_first_order h hf).
  - rewrite -ea_up_core in hf |- *.
    destruct (up_core ty) eqn:E; try discriminate hf.
    all: try solve [exfalso; exact (up_core_not_up _ _ _ _ E)].
    all: try solve [exfalso; exact (core_not_upA wfΣ hNorm hInj h _ _ _ E)].
    all: reflexivity.
Qed.

Lemma field_atom_subst_eq e : forall (fs ps ps' : list term) u u',
  field_atom #|fs| e = true -> subst0 (fs ++ ps) e@[u] = subst0 (fs ++ ps') e@[u'].
Proof.
  intros fs ps ps' u u' h.
  pose proof h as h0. unfold field_atom in h0. apply orb_true_iff in h0 as [h0|h0].
  - exact (first_order_subst_eq e fs ps ps' u u' h0).
  - rewrite (field_atom_subst_instance u _ _ h) (field_atom_subst_instance u' _ _ h).
    destruct e; try discriminate h0. reflexivity.
Qed.

Lemma field_chain_field_atom {Γ ty} {fs ps ps' : list term} {u u' S S'} :
  typing Σ Γ (subst0 (fs ++ ps) ty@[u]) (tSort S) ->
  typing Σ Γ (subst0 (fs ++ ps') ty@[u']) (tSort S') ->
  field_atom #|fs| (ea ty) = true ->
  Chain Σ Γ (subst0 (fs ++ ps) ty@[u]) (subst0 (fs ++ ps') ty@[u']).
Proof.
  intros h h' hfo. apply (field_chain_of_core h h').
  rewrite (core_field_atom h hfo) (field_atom_subst_eq _ fs ps ps' u u' hfo).
  apply chain_nil.
Qed.

Lemma field_chain_var {Γ ty} {fs ps ps' : list term} {u u' S S'} j :
  typing Σ Γ (subst0 (fs ++ ps) ty@[u]) (tSort S) ->
  typing Σ Γ (subst0 (fs ++ ps') ty@[u']) (tSort S') ->
  ea ty = tRel j -> #|fs| <= j -> j - #|fs| < #|ps| -> j - #|fs| < #|ps'| ->
  Chain Σ Γ (nth (j - #|fs|) ps (tRel 0)) (nth (j - #|fs|) ps' (tRel 0)) ->
  Chain Σ Γ (subst0 (fs ++ ps) ty@[u]) (subst0 (fs ++ ps') ty@[u']).
Proof.
  intros h h' e hle hlt hlt' ch. apply (field_chain_of_core h h').
  rewrite (shape_rel wfΣ hNorm hInj h j e).
  change ((tRel j)@[u']) with (tRel j). change ((tRel j)@[u]) with (tRel j).
  rewrite (subst0_rel_nth (fs ++ ps') j (nth (j - #|fs|) ps' (tRel 0))).
  { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. exact hlt'. }
  rewrite (subst0_rel_nth (fs ++ ps) j (nth (j - #|fs|) ps (tRel 0))).
  { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. exact hlt. }
  exact ch.
Qed.

(** ** The arity field *)

Lemma ea_upA_core f : ea (upA_core f) = ea f.
Proof. induction f; try reflexivity. cbn. assumption. Qed.

Lemma upA_core_shape f j : ea f = tRel j ->
  (upA_core f = tRel j) + (∑ s s' g, upA_core f = tUp s s' g).
Proof.
  induction f; cbn; intro e; try discriminate e.
  - left. exact e.
  - right. eexists _, _, _. reflexivity.
  - exact (IHf2 e).
Qed.

(** A lift at the head of a typed application is absurd. *)
Lemma app_head_not_up {Γ na a b A B s s' g x T} :
  typing Σ Γ (tApp na a b A B (tUp s s' g) x) T -> False.
Proof.
  intro h. destruct (inversion_App_parts h) as [hjA [hB [hf hx]]].
  destruct (inversion_tUp hf) as [hg [w l]].
  pose proof (type_Up _ _ _ _ _ hg w l) as h2.
  pose proof (typing_unique wfΣ _ _ _ _ hf h2) as ch.
  destruct (annotated_typing_boundary hf) as [sp hsp].
  exact (chain_prod_sort_absurd wfΣ hNorm hInj hsp ch).
Qed.

(** The head of a typed application whose head erases to a variable: under
    its arity lifts it is that variable. *)
Lemma app_head_core {Γ σ k u na a b A B f x T j} :
  typing Σ Γ (tApp na a b A B (subst σ k (upA_core f)@[u]) x) T ->
  ea f = tRel j -> upA_core f = tRel j.
Proof.
  intros h e. destruct (upA_core_shape f j e) as [e'|[s [s' [g e']]]]; [exact e'|].
  exfalso. rewrite e' in h. cbn in h. exact (app_head_not_up h).
Qed.

(** The argument of an arity field, in a context where the head is a
    variable whose type is an arity over a variable: it carries no lift
    (TO_REVIEW note 156). *)
Lemma app_arg_literal {G u na a b A B f x S0 jP k dP nD aD bD D C jD} :
  typing Σ G (tApp na a b A B f@[u] x) (tSort S0) ->
  ea f = tRel jP ->
  nth_error G jP = Some dP ->
  up_core dP.(decl_type) = tProd nD aD bD D C -> up_core D = tRel jD ->
  option_map decl_body (nth_error G (S (jP + jD))) = Some None ->
  first_order k (ea x) = true -> ea x = x.
Proof.
  intros h ef hn ec eD hnl hfo.
  rewrite -(subst_empty 0 f@[u]) in h.
  destruct (app_upA_chain f _ _ _ _ _ _ _ _ _ _ _ h) as (na' & a' & b' & A' & B' & S' & h' & _).
  pose proof (app_head_core h' ef) as ecore. rewrite ecore in h'.
  change ((tRel jP)@[u]) with (tRel jP) in h'. rewrite subst_empty in h'.
  destruct (inversion_App_parts h') as [hjA [hB [hf hx]]].
  pose proof (type_Rel _ _ _ _ (typing_wf_local hf) hn) as hr.
  pose proof (typing_unique wfΣ _ _ _ _ hr hf) as ch.
  destruct (annotated_typing_boundary hr) as [sr hsr].
  pose proof (chain_trans (chain_sym (chain_to_core hsr)) ch) as ch2.
  rewrite up_core_lift ec in ch2. cbn in ch2.
  destruct (up_core_typed hsr) as [sc hsc]. rewrite up_core_lift ec in hsc. cbn in hsc.
  destruct (chain_product_collapse wfΣ hNorm hInj hsc ch2) as [chA _].
  destruct (PCUICAlphaAdmissible.inversion_tProd hsc) as [hjD _].
  destruct hjD as [_ [sD [hD _]]]. cbn in hD.
  pose proof (chain_to_core hD) as chD. rewrite up_core_lift eD in chD.
  change (lift0 (S jP) (tRel jD)) with (tRel (S (jP + jD))) in chD.
  refine (no_lift_at_atom hx (chain_trans (chain_sym chA) chD) eq_refl _ hfo).
  apply dn_whnf_ne. apply dn_whne_rel. exact hnl.
Qed.

(** The two readings of an arity field are related by a chain, given the
    chain of the parameter it applies. *)
Lemma field_chain_arity {Γ ty} {fs ps ps' : list term} {u u' S S'} na a b A B f x jP :
  typing Σ Γ (subst0 (fs ++ ps) ty@[u]) (tSort S) ->
  typing Σ Γ (subst0 (fs ++ ps') ty@[u']) (tSort S') ->
  up_core ty = tApp na a b A B f x ->
  ea f = tRel jP -> #|fs| <= jP -> jP - #|fs| < #|ps| -> jP - #|fs| < #|ps'| ->
  ea x = x -> first_order #|fs| x = true ->
  (forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
     typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth (jP - #|fs|) ps (tRel 0)) x0) (tSort S1) ->
     typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth (jP - #|fs|) ps' (tRel 0)) x0) (tSort S2) ->
     Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth (jP - #|fs|) ps (tRel 0)) x0)
       (tApp n2 a2 b2 A2 B2 (nth (jP - #|fs|) ps' (tRel 0)) x0)) ->
  Chain Σ Γ (subst0 (fs ++ ps) ty@[u]) (subst0 (fs ++ ps') ty@[u']).
Proof.
  intros h h' ec ef hle hlt hlt' ex hfo har. apply (field_chain_of_core h h').
  destruct (along_typed _ _ _ _ _ _ h) as [S0 hc].
  destruct (along_typed _ _ _ _ _ _ h') as [S0' hc'].
  rewrite ec in hc, hc' |- *. cbn in hc, hc' |- *.
  rewrite -(first_order_subst_eq x fs ps ps' u u' hfo) in hc' |- *.
  destruct (app_upA_chain f _ _ _ _ _ _ _ _ _ _ _ hc) as (n1 & a1 & b1 & A1 & B1 & S1 & t1 & c1).
  destruct (app_upA_chain f _ _ _ _ _ _ _ _ _ _ _ hc') as (n2 & a2 & b2 & A2 & B2 & S2 & t2 & c2).
  pose proof (app_head_core t1 ef) as ecore. rewrite ecore in t1, t2, c1, c2.
  change ((tRel jP)@[u']) with (tRel jP) in t2, c2.
  change ((tRel jP)@[u]) with (tRel jP) in t1, c1.
  rewrite (subst0_rel_nth (fs ++ ps') jP (nth (jP - #|fs|) ps' (tRel 0))) in t2, c2.
  { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. exact hlt'. }
  rewrite (subst0_rel_nth (fs ++ ps) jP (nth (jP - #|fs|) ps (tRel 0))) in t1, c1.
  { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. exact hlt. }
  exact (chain_trans c1 (chain_trans (har _ _ _ _ _ _ _ _ _ _ _ _ _ t1 t2) (chain_sym c2))).
Qed.

(** ** The arguments of an own occurrence *)

(** A type that erases to a variable is that variable under lifts, and the
    lifts only go up. *)
Lemma tower_var_leq t : forall Γ σ k u j s r,
  ea t = tRel j ->
  typing Σ Γ (subst σ k t@[u]) (tSort s) -> typing Σ Γ (subst σ k (tRel j)) (tSort r) ->
  leq_sort Σ r s.
Proof.
  induction t; intros Γ σ k0 w j s0 r e h hX; cbn in e; try discriminate e.
  - injection e as ->. apply eq_leq_sort. exact (sort_of_type_compare wfΣ hNorm hInj hX h).
  - cbn in h. destruct (inversion_tUp h) as [hA [wf l]].
    pose proof (type_Up _ _ _ _ _ hA wf l) as h2.
    pose proof (sort_of_type_compare wfΣ hNorm hInj h2 h) as e2.
    pose proof (IHt _ _ _ _ _ _ _ e hA hX) as l1.
    etransitivity; [exact l1|]. etransitivity; [exact l|]. apply eq_leq_sort. exact e2.
  - exfalso. cbn in h. exact (upA_not_sorted wfΣ hNorm hInj h).
Qed.

(** At the sort of the variable itself the lifts are trivial, and the type
    converts to the variable. *)
Lemma tower_var_conv t : forall Γ σ k u j s r,
  ea t = tRel j ->
  typing Σ Γ (subst σ k t@[u]) (tSort s) -> typing Σ Γ (subst σ k (tRel j)) (tSort r) ->
  eq_sort Σ r s ->
  conv Γ (subst σ k t@[u]) (subst σ k (tRel j)) (tSort s).
Proof.
  induction t; intros Γ σ k0 w j s0 r e h hX ers; cbn in e; try discriminate e.
  - injection e as ->. exact (conv_Refl typing Σ Γ _ _ h).
  - cbn in h |- *. destruct (inversion_tUp h) as [hA [wf l]].
    pose proof (type_Up _ _ _ _ _ hA wf l) as h2.
    pose proof (sort_of_type_compare wfΣ hNorm hInj h2 h) as e2.
    pose proof (tower_var_leq t _ _ _ _ _ _ _ e hA hX) as l1.
    assert (e1 : eq_sort Σ r (subst_instance_sort w s)).
    { apply leq_sort_antisym; [exact l1|].
      etransitivity; [exact l|]. apply eq_leq_sort. etransitivity; [exact e2|]. symmetry. exact ers. }
    pose proof (IHt _ _ _ _ _ _ _ e hA hX e1) as c2.
    assert (e12 : eq_sort Σ (subst_instance_sort w s) (subst_instance_sort w s')).
    { etransitivity; [symmetry; exact e1|]. etransitivity; [exact ers|]. symmetry. exact e2. }
    pose proof (conv_up_refl typing Σ Γ _ _ _ hA wf e12) as c1.
    pose proof (conversion_retype wfΣ c1 h) as c1'.
    pose proof (conversion_retype wfΣ c2 (conv_typing wfΣ _ _ _ _ c1').2) as c2'.
    exact (conv_Trans typing Σ Γ _ _ _ _ (typing_closed_context h) c1' c2').
  - exfalso. cbn in h. exact (upA_not_sorted wfΣ hNorm hInj h).
Qed.

(** At a type related by a chain to a node of an inductive type, a term that
    erases to a variable is that variable. *)
Lemma atom_var_literal t : forall Γ σ k u j T X,
  ea t = tRel j ->
  typing Σ Γ (subst σ k t@[u]) T -> Chain Σ Γ T X -> atom X = true -> whnf Σ Γ X ->
  subst σ k t@[u] = subst σ k (tRel j).
Proof.
  destruct t; intros Γ σ k0 w j T X e h ch hX wX; cbn in e; try discriminate e.
  - injection e as ->. reflexivity.
  - exfalso. cbn in h. destruct (inversion_tUp h) as [hA [wf l]].
    pose proof (type_Up _ _ _ _ _ hA wf l) as h2.
    destruct (annotated_typing_boundary h2) as [s0 hs].
    exact (chain_former_atom_absurd (W := tSort _) I hs hX wX
      (chain_trans (typing_unique wfΣ _ _ _ _ h2 h) ch)).
  - exfalso. cbn in h.
    destruct (PCUICAlphaAdmissible.inversion_tUpA h)
      as (na1 & sA1 & sB1 & A1 & B1 & s1 & sT & sU & e0 & hg & hT & hc & hws & hle & hU).
    rewrite e0 in h, hg, hT, hU.
    pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant h) hws hle hU) as h2.
    cbn [PCUICAst.arity_up] in h2, hU.
    exact (chain_former_atom_absurd (W := tProd _ _ _ _ _) I hU hX wX
      (chain_trans (typing_unique wfΣ _ _ _ _ h2 h) ch)).
Qed.

(** The arguments of an own occurrence, read against a telescope whose
    entries are sorts or closed nodes, convert to the parameter values. *)
Lemma own_args_rconv (tel : context) : forall Γ σ u s1 s2 args0 vals,
  forallb (fun d => match d.(decl_body) with Some _ => false | None => own_entry d.(decl_type) end)
    tel = true ->
  ctx_inst (typing Σ) Γ (map (fun t => subst0 σ t@[u]) args0) (subst_telescope s1 0 tel@[u]) ->
  ctx_inst (typing Σ) Γ vals (subst_telescope s2 0 tel@[u]) ->
  All2 (fun t v => ∑ j, (ea t = tRel j) × (v = subst0 σ (tRel j))) args0 vals ->
  All2 (rconv (Σ := Σ) Γ) (map (fun t => subst0 σ t@[u]) args0) vals.
Proof.
  induction tel as [|d tel0 ih]; intros Γ σ u s1 s2 args0 vals hm h1 h2 ha.
  - cbn in h1, h2. depelim h1. depelim h2. destruct args0; [|discriminate]. constructor.
  - cbn [forallb] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd; [discriminate|].
    rewrite subst_instance_cons subst_telescope_cons in h1.
    rewrite subst_instance_cons subst_telescope_cons in h2.
    destruct args0 as [|t args0]; [cbn in h1; depelim h1|].
    destruct vals as [|v vals]; [depelim ha|].
    depelim ha. destruct s as [j [ej ev]].
    cbn in h1, h2. depelim h1. depelim h2.
    match goal with h : _ ;;; _ |- subst0 σ t@[u] : _ |- _ =>
      assert (ht : Σ ;;; Γ |- subst0 σ t@[u] : subst s1 0 ty@[u]) by exact h; clear h end.
    match goal with h : _ ;;; _ |- v : _ |- _ =>
      assert (hv : Σ ;;; Γ |- v : subst s2 0 ty@[u]) by exact h; clear h end.
    rewrite -(subst_app_telescope [_] s1 0) in h1.
    rewrite -(subst_app_telescope [_] s2 0) in h2.
    cbn [map]. constructor; [|exact (ih _ _ _ _ _ _ _ hm h1 h2 ha)].
    destruct (annotated_typing_boundary ht) as [S1 hT1].
    destruct (annotated_typing_boundary hv) as [S2 hT2].
    pose proof (along_lower _ _ _ _ _ _ _ hT1 ht) as ht'.
    pose proof (along_lower _ _ _ _ _ _ _ hT2 hv) as hv'.
    unfold own_entry in hd.
    destruct (ea ty) eqn:E; try discriminate hd.
    + rewrite (shape_sort wfΣ hNorm hInj hT1 _ E) in ht', hv'. cbn in ht', hv'.
      subst v.
      pose proof (tower_var_conv t _ _ _ _ _ _ _ ej ht' hv' ltac:(reflexivity)) as c.
      intros A hA. exact (conversion_retype wfΣ c hA).
    + destruct args; [|discriminate hd].
      assert (hfo : first_order 0 (ea ty) = true) by (rewrite E; exact hd).
      rewrite (shape_atom wfΣ hNorm hInj hT1 hfo) in ht'.
      pose proof (core_first_order hT1 hfo) as ec. rewrite ec E in ht'.
      subst v.
      assert (el : subst0 σ t@[u] = subst0 σ (tRel j)).
      { eapply (atom_var_literal t _ _ _ _ _ _ _ ej ht').
        - apply chain_nil.
        - reflexivity.
        - apply dn_whnf_ind. }
      rewrite el.
      intros A hA. exact (conv_Refl typing Σ Γ _ _ hA).
Qed.

Lemma conv_ctx_inst_of_rconv {Γ args args' Ξ} :
  ctx_inst (typing Σ) Γ args Ξ ->
  All2 (rconv (Σ := Σ) Γ) args args' ->
  conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ t v A) Γ args args' Ξ.
Proof.
  intro h.
  induction h as [|na sd t i inst Ξ' hi h ih|na sd b t inst Ξ' h ih] in args' |- *;
    intro ha.
  - depelim ha. constructor.
  - depelim ha. constructor; [now auto|now auto].
  - constructor. now auto.
Qed.

Lemma is_rels_own k n : forall (args0 : list term) (σ : list term),
  is_rels k n (map ea args0) = true ->
  All2 (fun t v => ∑ j, (ea t = tRel j) × (v = subst0 σ (tRel j)))
    args0 (map (subst0 σ) (map ea args0)).
Proof.
  induction n as [|n ih]; intros [|a args0] σ h; cbn in h; try discriminate.
  - constructor.
  - destruct (ea a); discriminate.
  - destruct (ea a) eqn:E; try discriminate.
    apply andb_true_iff in h as [_ h]. cbn [map]. rewrite E.
    constructor; [|exact (ih _ _ h)].
    eexists; split; [exact E|reflexivity].
Qed.

(** The node of an own occurrence converts to the node at the parameter
    values. *)
Lemma own_core_conv {Γ i mdecl idecl u} {fs ps : list term} {args0 S} :
  declared_inductive Σ i mdecl idecl ->
  own_params mdecl idecl = true ->
  #|ps| = #|mdecl.(ind_params)| ->
  is_rels #|fs| #|mdecl.(ind_params)| (map ea args0) = true ->
  ctx_inst (typing Σ) Γ (List.rev ps) (List.rev (subst_instance u mdecl.(ind_params))) ->
  typing Σ Γ (tInd i u (map (fun t => subst0 (fs ++ ps) t@[u]) args0)) (tSort S) ->
  convSpec0 typing Σ Γ (tInd i u (map (fun t => subst0 (fs ++ ps) t@[u]) args0))
    (tInd i u (List.rev ps)) (tSort S).
Proof.
  intros hd ho hl hr hps h.
  destruct (PCUICAlphaAdmissible.inversion_tInd h) as (md' & id' & wfl & hd' & cu & hci).
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
    (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd)) as [e1 e2].
  subst md' id'.
  unfold own_params in ho. unfold ind_telescope in hci.
  destruct (ind_indices idecl) eqn:Ei; [|discriminate ho].
  cbn in hci. unfold app_context in hci. cbn in hci.
  pose proof (is_rels_own _ _ _ (fs ++ ps) hr) as ha.
  rewrite (is_rels_subst _ _ _ fs ps hr eq_refl ltac:(lia)) in ha.
  rewrite -hl firstn_all in ha.
  rewrite -(forallb_rev _ (ind_params mdecl)) in ho.
  assert (hci' : ctx_inst (typing Σ) Γ (map (fun t => subst0 (fs ++ ps) t@[u]) args0)
            (subst_telescope [] 0 (subst_instance u (List.rev (ind_params mdecl))))).
  { rewrite subst_telescope_empty -rev_subst_instance. exact hci. }
  assert (hps' : ctx_inst (typing Σ) Γ (List.rev ps)
            (subst_telescope [] 0 (subst_instance u (List.rev (ind_params mdecl))))).
  { rewrite subst_telescope_empty -rev_subst_instance. exact hps. }
  pose proof (own_args_rconv _ _ _ _ _ _ _ _ ho hci' hps' ha) as hall.
  refine (conversion_retype wfΣ _ h).
  eapply (conv_Ind typing Σ Γ i u u _ _ mdecl idecl wfl hd cu cu).
  - reflexivity.
  - unfold ind_telescope. rewrite Ei. cbn. unfold app_context. cbn.
    exact (conv_ctx_inst_of_rconv hci hall).
Qed.

(** ** The walk of the fields *)

Lemma shape_app {Γ σ k u S ty} (h : typing Σ Γ (subst σ k ty@[u]) (tSort S)) n a b A B f x :
  ea ty = tApp n a b A B f x ->
  ∑ na sa sb A' B' f' x', (up_core ty = tApp na sa sb A' B' f' x') × (ea f' = f) × (ea x' = x).
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e.
  all: try solve [exfalso; exact (up_core_not_up _ _ _ _ E)].
  all: try solve [exfalso; exact (core_not_upA wfΣ hNorm hInj h _ _ _ E)].
  pose proof (f_equal (fun t => match t with tApp _ _ _ _ _ g _ => g | _ => t end) e) as ef.
  pose proof (f_equal (fun t => match t with tApp _ _ _ _ _ _ y => y | _ => t end) e) as ex.
  cbn in ef, ex. do 7 eexists. split; [reflexivity|split; assumption].
Qed.

Lemma shape_ind {Γ σ k u S ty} (h : typing Σ Γ (subst σ k ty@[u]) (tSort S)) j uj args :
  ea ty = tInd j uj args ->
  ∑ args0, (up_core ty = tInd j uj args0) × (map ea args0 = args).
Proof.
  intro e. rewrite -ea_up_core in e.
  destruct (up_core ty) eqn:E; cbn in e; try discriminate e.
  all: try solve [exfalso; exact (up_core_not_up _ _ _ _ E)].
  all: try solve [exfalso; exact (core_not_upA wfΣ hNorm hInj h _ _ _ E)].
  injection e as -> -> e. eexists. split; [reflexivity|exact e].
Qed.

Lemma arity_field_ok_inv mdecl k ty : arity_field_ok mdecl k ty = true ->
  ∑ n a b A B jP x n0 a0 b0 j l,
    (ea ty = tApp n a b A B (tRel jP) x) × (first_order k x = true) × (k <= jP) ×
    (option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) (jP - k))
       = Some (tProd n0 a0 b0 (tRel j) (tSort l))) ×
    ((jP - k) + 1 + j < #|mdecl.(ind_params)|).
Proof.
  unfold arity_field_ok. intro h.
  destruct (ea ty) eqn:E; cbn in h; try discriminate h.
  match goal with E : ea ty = tApp _ _ _ _ _ ?f _ |- _ => destruct f; try discriminate h end.
  apply andb_true_iff in h as [h hm]. apply andb_true_iff in h as [hfo hle].
  destruct (option_map (fun d => ea (decl_type d)) (nth_error (ind_params mdecl) (n - k)))
    as [e0|] eqn:hp; [|discriminate hm].
  destruct e0; try discriminate hm.
  match goal with hp : _ = Some (tProd _ _ _ ?D ?C) |- _ =>
    destruct D; try discriminate hm; destruct C; try discriminate hm end.
  apply Nat.leb_le in hle. apply Nat.ltb_lt in hm.
  do 12 eexists. repeat split; try eassumption; reflexivity.
Qed.

Lemma option_map_nth_lt {A B} (f : A -> B) (l : list A) m y :
  option_map f (nth_error l m) = Some y -> m < #|l|.
Proof.
  destruct (nth_error l m) eqn:E; [|discriminate]. intros _. exact (nth_error_Some_length E).
Qed.

(** The argument of an arity field carries no lift.  This is a property of
    the declaration, proved in the context of its own variables. *)
Definition field_literal (ty : term) : Prop :=
  forall na a b A B f x, up_core ty = tApp na a b A B f x -> ea x = x.

Lemma fields_retype {Γ own i mdecl idecl u u'} {ps ps' : list term} :
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m l, option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m) = Some (tSort l) ->
     Chain Σ Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  (forall m n0 a0 b0 j l,
     option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m)
       = Some (tProd n0 a0 b0 (tRel j) (tSort l)) ->
     forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
     typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth m ps (tRel 0)) x0) (tSort S1) ->
     typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth m ps' (tRel 0)) x0) (tSort S2) ->
     Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth m ps (tRel 0)) x0)
       (tApp n2 a2 b2 A2 B2 (nth m ps' (tRel 0)) x0)) ->
  (own = true ->
     (own_params mdecl idecl = true) ×
     ctx_inst (typing Σ) Γ (List.rev ps) (List.rev (subst_instance u mdecl.(ind_params))) ×
     ctx_inst (typing Σ) Γ (List.rev ps') (List.rev (subst_instance u' mdecl.(ind_params))) ×
     Chain Σ Γ (tInd i u (List.rev ps)) (tInd i u' (List.rev ps'))) ->
  forall ftel fs fields,
  fields_ok own i mdecl #|fs| ftel = true ->
  All (fun d => field_literal d.(decl_type)) ftel ->
  wf_local Σ (Γ ,,, List.rev (subst_telescope (fs ++ ps') 0 (subst_instance u' ftel))) ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps) 0 (subst_instance u ftel)) ->
  ctx_inst (typing Σ) Γ fields (subst_telescope (fs ++ ps') 0 (subst_instance u' ftel)).
Proof.
  intros hdecl cu cu' hl hl' hsort harity hown.
  induction ftel as [|d ftel ih]; intros fs fields hok hlit hwf hc.
  - cbn in hc. depelim hc. constructor.
  - destruct d as [na [b|] ty sd]; cbn in hok; [discriminate|].
    apply andb_true_iff in hok as [hd hok].
    depelim hlit. cbn in f.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hwf. cbn in hwf.
    depelim hc.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons. cbn.
    rewrite -(subst_app_telescope [_] (fs ++ ps) 0) in hc.
    match goal with H : typing _ _ i0 _ |- _ => rename H into ht end.
    change (typing Σ Γ i0 (subst0 (fs ++ ps) ty@[u])) in ht.
    apply wf_tel_head in hwf.
    destruct (wf_tel_sorted Γ _ _ (subst0 (fs ++ ps') ty@[u']) _ hwf) as [S2 hT2].
    destruct (annotated_typing_boundary ht) as [S1 hT1].
    assert (ch : Chain Σ Γ (subst0 (fs ++ ps) ty@[u]) (subst0 (fs ++ ps') ty@[u'])).
    2:{ pose proof (chain_retype wfΣ ch ht) as ht2.
        pose proof (wf_tel_step wfΣ _ _ _ _ _ i0 hwf ht2) as hwf'.
        rewrite -(subst_app_telescope [i0] (fs ++ ps') 0) in hwf'.
        constructor; [exact ht2|].
        rewrite -(subst_app_telescope [_] (fs ++ ps') 0).
        exact (ih (i0 :: fs) inst hok hlit hwf' hc). }
    unfold field_ok in hd.
    destruct (field_atom #|fs| (ea ty)) eqn:hfo; [|
      destruct (arity_field_ok mdecl #|fs| ty) eqn:har; [|cbn in hd]].
    + exact (field_chain_field_atom hT1 hT2 hfo).
    + destruct (arity_field_ok_inv _ _ _ har)
        as (n & a & b & A & B & jP & x & n0 & a0 & b0 & j & l & E & hfx & hle & hp & hjl).
      destruct (shape_app hT1 _ _ _ _ _ _ _ E)
        as (na1 & sa1 & sb1 & A1 & B1 & f1 & x1 & ec & ef & ex).
      pose proof (f _ _ _ _ _ _ _ ec) as elit.
      rewrite elit in ex. subst x.
      pose proof (option_map_nth_lt _ _ _ _ hp) as hlt.
      refine (field_chain_arity _ _ _ _ _ _ _ jP hT1 hT2 ec ef hle ltac:(lia) ltac:(lia)
                elit hfx _).
      exact (harity _ _ _ _ _ _ hp).
    + destruct (ea ty) eqn:E.
      all: try solve [apply andb_true_iff in hd as [_ hoc]; discriminate hoc].
      * apply andb_true_iff in hd as [hle hp]. apply Nat.leb_le in hle.
        destruct (option_map (fun d => ea (decl_type d)) (nth_error (ind_params mdecl) (n - #|fs|)))
          as [e0|] eqn:hp'; [|discriminate hp].
        destruct e0; try discriminate hp.
        pose proof (option_map_nth_lt _ _ _ _ hp') as hlt.
        exact (field_chain_var n hT1 hT2 E hle ltac:(lia) ltac:(lia) (hsort _ _ hp')).
      * apply andb_true_iff in hd as [ho hd]. cbn in hd.
        apply andb_true_iff in hd as [hd hr]. apply andb_true_iff in hd as [hj hu].
        apply eqb_eq in hj. apply eqb_eq in hu. subst ind ui.
        destruct (hown ho) as [hop [hps [hps' chown]]].
        destruct (shape_ind hT1 _ _ _ E) as [args0 [ec em]]. subst args.
        refine (field_chain_of_core hT1 hT2 _).
        destruct (along_typed _ _ _ _ _ _ hT1) as [R1 hc1].
        destruct (along_typed _ _ _ _ _ _ hT2) as [R2 hc2].
        rewrite ec in hc1, hc2 |- *.
        set (X := Instance.of_level_instance (abstract_instance (ind_universes mdecl))) in *.
        change (typing Σ Γ (tInd i (subst_instance u X)
          (map (subst0 (fs ++ ps)) (map (subst_instance u) args0))) (tSort R1)) in hc1.
        change (typing Σ Γ (tInd i (subst_instance u' X)
          (map (subst0 (fs ++ ps')) (map (subst_instance u') args0))) (tSort R2)) in hc2.
        change (Chain Σ Γ (tInd i (subst_instance u X)
          (map (subst0 (fs ++ ps)) (map (subst_instance u) args0)))
          (tInd i (subst_instance u' X)
          (map (subst0 (fs ++ ps')) (map (subst_instance u') args0)))).
        unfold X in *. rewrite (PCUICUnivSubstitutionConv.subst_instance_id_mdecl Σ u mdecl cu) in hc1 |- *.
        rewrite (PCUICUnivSubstitutionConv.subst_instance_id_mdecl Σ u' mdecl cu') in hc2 |- *.
        rewrite !map_map in hc1, hc2 |- *.
        pose proof (own_core_conv hdecl hop hl hr hps hc1) as c1.
        pose proof (own_core_conv hdecl hop hl' hr hps' hc2) as c2.
        exact (chain_trans (chain_of_conv c1)
                 (chain_trans chown (chain_sym (chain_of_conv c2)))).
Qed.

(** ** The argument of an arity field is literal *)

Lemma shape_prod_typed {Γ T S} n a b j l :
  typing Σ Γ T (tSort S) -> ea T = tProd n a b (tRel j) (tSort l) ->
  ∑ na sA sB D C, (up_core T = tProd na sA sB D C) × (ea D = tRel j).
Proof.
  intros h e. rewrite -ea_up_core in e.
  destruct (up_core_typed h) as [s0 h0].
  destruct (up_core T) eqn:E; cbn in e; try discriminate e.
  all: try solve [exfalso; exact (up_core_not_up _ _ _ _ E)].
  all: try solve [exfalso; exact (upA_not_sorted wfΣ hNorm hInj h0)].
  pose proof (f_equal (fun t => match t with tProd _ _ _ D _ => D | _ => t end) e) as eD.
  cbn in eD. do 5 eexists. split; [reflexivity|exact eD].
Qed.

Lemma shape_rel_typed {Γ T S} j :
  typing Σ Γ T (tSort S) -> ea T = tRel j -> up_core T = tRel j.
Proof.
  intros h e. rewrite -ea_up_core in e.
  destruct (up_core_typed h) as [s0 h0].
  destruct (up_core T) eqn:E; cbn in e; try discriminate e.
  all: try solve [exfalso; exact (up_core_not_up _ _ _ _ E)].
  all: try solve [exfalso; exact (upA_not_sorted wfΣ hNorm hInj h0)].
  exact e.
Qed.

Lemma app_arg_literal_tel {G u na a b A B f x S0 jP k dP n0 a0 b0 jD l} :
  typing Σ G (tApp na a b A B f@[u] x) (tSort S0) ->
  ea f = tRel jP ->
  nth_error G jP = Some dP ->
  ea dP.(decl_type) = tProd n0 a0 b0 (tRel jD) (tSort l) ->
  option_map decl_body (nth_error G (S (jP + jD))) = Some None ->
  first_order k (ea x) = true -> ea x = x.
Proof.
  intros h ef hn ec hnl hfo.
  rewrite -(subst_empty 0 f@[u]) in h.
  destruct (app_upA_chain f _ _ _ _ _ _ _ _ _ _ _ h) as (na' & a' & b' & A' & B' & S' & h' & _).
  pose proof (app_head_core h' ef) as ecore. rewrite ecore in h'.
  change ((tRel jP)@[u]) with (tRel jP) in h'. rewrite subst_empty in h'.
  destruct (inversion_App_parts h') as [hjA [hB [hf hx]]].
  pose proof (type_Rel _ _ _ _ (typing_wf_local hf) hn) as hr.
  pose proof (typing_unique wfΣ _ _ _ _ hr hf) as ch.
  destruct (annotated_typing_boundary hr) as [sr hsr].
  pose proof (chain_trans (chain_sym (chain_to_core hsr)) ch) as ch2.
  destruct (shape_prod_typed (T := lift0 (S jP) (decl_type dP)) n0 a0 b0 (S (jP + jD)) l hsr
              ltac:(rewrite erase_lift ec; reflexivity))
    as (na1 & sA1 & sB1 & D1 & C1 & ec1 & eD1).
  rewrite ec1 in ch2.
  destruct (up_core_typed hsr) as [sc hsc]. rewrite ec1 in hsc.
  destruct (chain_product_collapse wfΣ hNorm hInj hsc ch2) as [chA _].
  destruct (PCUICAlphaAdmissible.inversion_tProd hsc) as [hjD _].
  destruct hjD as [_ [sD [hD _]]]. cbn in hD.
  pose proof (chain_to_core hD) as chD. rewrite (shape_rel_typed _ hD eD1) in chD.
  refine (no_lift_at_atom hx (chain_trans (chain_sym chA) chD) eq_refl _ hfo).
  apply dn_whnf_ne. apply dn_whne_rel. exact hnl.
Qed.

Lemma ea_instance_fix x u k :
  ea x@[u] = x@[u] -> first_order k (ea x) = true -> ea x = x.
Proof.
  intros e hfo.
  rewrite erase_subst_instance (first_order_subst_instance _ _ _ hfo) in e.
  destruct x; cbn in e, hfo |- *; try discriminate hfo; try reflexivity.
  all: try solve [destruct args; [reflexivity|discriminate hfo]].
  all: rewrite e in hfo; discriminate hfo.
Qed.

Lemma fields_literal_gen {own i mdecl u} (ftel : context) : forall G k,
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     ∑ d', (nth_error G (k + m) = Some d') × (decl_body d' = None) ×
           (decl_type d' = subst_instance u (decl_type d))) ->
  wf_local Σ (G ,,, List.rev (subst_instance u ftel)) ->
  fields_ok own i mdecl k ftel = true ->
  All (fun d => field_literal d.(decl_type)) ftel.
Proof.
  induction ftel as [|d ftel ih]; intros G k HG hwf hok; [constructor|].
  destruct d as [na [b|] ty sd]; cbn in hok; [discriminate|].
  apply andb_true_iff in hok as [hd hok].
  rewrite PCUICUnivSubst.subst_instance_cons in hwf.
  apply wf_tel_head in hwf.
  destruct (wf_tel_sorted G _ _ ty@[u] _ hwf) as [S0 hT].
  constructor.
  2:{ refine (ih _ (S k) _ hwf hok). intros m d hm.
      destruct (HG m d hm) as [d' [hn hrest]]. exists d'. split; [exact hn|exact hrest]. }
  cbn. intros na1 a1 b1 A1 B1 f x ec.
  pose proof (ea_up_core ty) as E0. rewrite ec in E0. cbn in E0.
  unfold field_ok in hd. rewrite -E0 in hd.
  cbn [field_atom first_order closed_const orb] in hd.
  destruct (arity_field_ok mdecl k ty) eqn:har.
  2:{ cbn in hd. rewrite andb_false_r in hd. discriminate hd. }
  destruct (arity_field_ok_inv _ _ _ har)
    as (n & a & b & A & B & jP & x0 & n0 & a0 & b0 & j & l & E & hfx & hle & hp & hjl).
  rewrite -E0 in E. injection E as _ _ _ _ _ ef ex.
  destruct (nth_error (ind_params mdecl) (jP - k)) as [dp|] eqn:hdp; [|discriminate hp].
  cbn in hp. injection hp as hp.
  destruct (HG _ _ hdp) as [dp' [hn [_ etp]]].
  assert (ek : (k + (jP - k))%nat = jP) by lia. rewrite ek in hn.
  destruct (nth_error (ind_params mdecl) (jP - k + 1 + j)) as [d2|] eqn:hd2.
  2:{ apply nth_error_None in hd2. lia. }
  destruct (HG _ _ hd2) as [d2' [hn2 [hb2 _]]].
  assert (ek2 : (k + (jP - k + 1 + j))%nat = S (jP + j)) by lia. rewrite ek2 in hn2.
  destruct (up_core_typed hT) as [sc hc].
  rewrite up_core_subst_instance ec in hc. cbn in hc.
  assert (el : ea x@[u] = x@[u]).
  { eapply (app_arg_literal_tel (k := k) hc ef hn).
    - rewrite etp erase_subst_instance hp. cbn. reflexivity.
    - rewrite hn2. cbn. rewrite hb2. reflexivity.
    - rewrite erase_subst_instance ex (first_order_subst_instance _ _ _ hfx). exact hfx. }
  refine (ea_instance_fix _ _ k el _). rewrite ex. exact hfx.
Qed.

(** ** The walk over the parameters and fields of a constructor *)

Lemma no_let_nth (Δ : context) : context_assumptions Δ = #|Δ| ->
  forall m d, nth_error Δ m = Some d -> decl_body d = None.
Proof.
  induction Δ as [|[na [b|] ty sd] Δ ih]; cbn; intros h m d hm.
  - destruct m; discriminate hm.
  - pose proof (context_assumptions_length_bound Δ). lia.
  - destruct m; cbn in hm; [injection hm as <-; reflexivity|].
    eapply ih; [lia|exact hm].
Qed.

Lemma ctor_walk_retype {Γ own i k mdecl idecl cdecl u u'} {pars pars' fields : list term} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)| ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = #|mdecl.(ind_params)| -> #|pars'| = #|mdecl.(ind_params)| ->
  (forall m l, option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m) = Some (tSort l) ->
     Chain Σ Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0))) ->
  (forall m n0 a0 b0 j l,
     option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m)
       = Some (tProd n0 a0 b0 (tRel j) (tSort l)) ->
     forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
     typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0) (tSort S1) ->
     typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0) (tSort S2) ->
     Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0)
       (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0)) ->
  (own = true ->
     (own_params mdecl idecl = true) ×
     ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u mdecl.(ind_params))) ×
     Chain Σ Γ (tInd i u pars) (tInd i u' pars')) ->
  fields_ok own i mdecl 0 (List.rev cdecl.(cstr_args)) = true ->
  ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u' mdecl.(ind_params))) ->
  ctx_inst (typing Σ) Γ (pars ++ fields) (List.rev (cstr_telescope i mdecl cdecl u)) ->
  ctx_inst (typing Σ) Γ (pars' ++ fields) (List.rev (cstr_telescope i mdecl cdecl u')).
Proof.
  intros wfΓ hdc hnl cu cu' hl hl' hsort harity hown hok hp hc.
  pose proof (conv_boundary_cstr_telescope wfΓ hdc cu) as wfu.
  pose proof (conv_boundary_cstr_telescope wfΓ hdc cu') as wfu'.
  unfold cstr_telescope in wfu, wfu'. rewrite app_context_assoc in wfu, wfu'.
  unfold cstr_telescope, app_context in hc |- *.
  rewrite rev_app_distr in hc. rewrite rev_app_distr.
  assert (ha : context_assumptions (List.rev (subst_instance u mdecl.(ind_params))) = #|pars|).
  { rewrite context_assumptions_rev context_assumptions_subst_instance hnl hl. reflexivity. }
  destruct (ctx_inst_app_split ha hc) as [s [hs hf]].
  apply make_context_subst_no_let in hs.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs. subst s.
  rewrite rev_subst_instance in hf.
  assert (hlit : All (fun d => field_literal d.(decl_type)) (List.rev cdecl.(cstr_args))).
  { refine (fields_literal_gen (u := u) _ (Γ ,,, subst_instance u mdecl.(ind_params)) 0 _ _ hok).
    - intros m d hm. eexists. split; [|split].
      + cbn. unfold app_context. rewrite nth_error_app_lt.
        { len. exact (nth_error_Some_length hm). }
        unfold subst_instance, subst_instance_context, map_context_su.
        rewrite nth_error_map hm. reflexivity.
      + cbn. rewrite (no_let_nth _ hnl _ _ hm). reflexivity.
      + reflexivity.
    - rewrite -rev_subst_instance List.rev_involutive. exact wfu. }
  pose proof (ctx_inst_sub_spec hp) as hs'.
  apply make_context_subst_no_let in hs'.
  2:{ rewrite context_assumptions_rev context_assumptions_subst_instance hnl. now len. }
  rewrite app_nil_r in hs'.
  assert (wft : wf_local Σ (Γ ,,, List.rev (subst_telescope ([] ++ List.rev pars') 0
            (subst_instance u' (List.rev cdecl.(cstr_args)))))).
  { rewrite rev_subst_telescope -rev_subst_instance List.rev_involutive. cbn [app].
    try rewrite app_context_assoc in wfu'.
    assert (wfp : wf_local Σ (Γ ,,, subst_instance u' (ind_params mdecl))).
    { refine (fst (All_local_env_app_inv
        (wfu' : All_local_env _ ((Γ ,,, subst_instance u' (ind_params mdecl)) ,,,
                  subst_instance u' (cstr_args cdecl))))). }
    pose proof (ctx_inst_subslet wfp hp) as sub. rewrite hs' in sub.
    exact (substitution_wf_local sub wfu'). }
  assert (hdi : declared_inductive Σ i mdecl idecl) by exact (proj1 hdc).
  pose proof (fields_retype (own := own) (ps := List.rev pars)
    (ps' := List.rev pars') hdi cu cu'
    ltac:(len; exact hl) ltac:(len; exact hl') hsort harity) as hfr.
  eapply (ctx_inst_app hp).
  rewrite hs'. rewrite rev_subst_instance.
  refine (hfr _ (List.rev cdecl.(cstr_args)) [] fields hok hlit wft hf).
  intro ho. destruct (hown ho) as [hop [hpu chown]].
  rewrite !List.rev_involutive. repeat split; assumption.
Qed.

(** ** The entries of a node, read off the erased agreement

    The agreement of two argument lists gives a chain at a sort entry and a
    chain of applications at an arity entry.  The erased agreement is guarded
    by typing, which the walk of the left arguments provides. *)
Lemma args_chain_sort_nth {Γ u u'} : forall tel s s' args args' m d l,
  context_assumptions tel = #|tel| ->
  args_chain Σ Γ u u' s s' tel args args' ->
  ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
  nth_error tel m = Some d -> ea d.(decl_type) = tSort l ->
  Chain Σ Γ (nth m args (tRel 0)) (nth m args' (tRel 0)).
Proof.
  intros tel s s' args args' m d l hnl h.
  induction h as [|s s' d0 tel a a' args args' e h IH] in m, hnl |- *; intros hc hm hd.
  - destruct m; discriminate hm.
  - destruct d0 as [na [b|] ty sd].
    { cbn in hnl. pose proof (context_assumptions_length_bound tel). lia. }
    cbn in hnl.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    rewrite -(subst_app_telescope [_] s 0) in hc.
    match goal with H : typing _ _ a _ |- _ => rename H into ht end.
    change (typing Σ Γ a (subst0 s ty@[u])) in ht.
    destruct m as [|m]; cbn in hm.
    + noconf hm. cbn in hd, e.
      destruct (annotated_typing_boundary ht) as [S1 hT1].
      pose proof (shape_sort wfΣ hNorm hInj hT1 _ hd) as ec.
      unfold entry_chain in e. rewrite ec in e.
      pose proof (along_lower _ _ _ _ _ _ _ hT1 ht) as ht'. rewrite ec in ht'.
      exact (e _ ht').
    + cbn [nth]. exact (IH m ltac:(lia) hc hm hd).
Qed.

Lemma args_chain_arity_nth {Γ u u'} : forall tel s s' args args' m d n0 a0 b0 j l,
  context_assumptions tel = #|tel| ->
  args_chain Σ Γ u u' s s' tel args args' ->
  ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
  nth_error tel m = Some d -> ea d.(decl_type) = tProd n0 a0 b0 (tRel j) (tSort l) ->
  forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
    typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth m args (tRel 0)) x0) (tSort S1) ->
    typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth m args' (tRel 0)) x0) (tSort S2) ->
    Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth m args (tRel 0)) x0)
      (tApp n2 a2 b2 A2 B2 (nth m args' (tRel 0)) x0).
Proof.
  intros tel s s' args args' m d n0 a0 b0 j l hnl h.
  induction h as [|s s' d0 tel a a' args args' e h IH] in m, hnl |- *; intros hc hm hd.
  - destruct m; discriminate hm.
  - destruct d0 as [na [b|] ty sd].
    { cbn in hnl. pose proof (context_assumptions_length_bound tel). lia. }
    cbn in hnl.
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    rewrite -(subst_app_telescope [_] s 0) in hc.
    match goal with H : typing _ _ a _ |- _ => rename H into ht end.
    change (typing Σ Γ a (subst0 s ty@[u])) in ht.
    destruct m as [|m]; cbn in hm.
    2:{ cbn [nth]. exact (IH m ltac:(lia) hc hm hd). }
    noconf hm. cbn in hd, e. cbn [nth].
    intros x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2 hL hR.
    destruct (annotated_typing_boundary ht) as [S0 hT0].
    destruct (shape_prod wfΣ hNorm hInj hT0 _ _ _ _ _ hd)
      as (na1 & sA & sB & D & C & ec & eD & eC).
    destruct (along_typed _ _ _ _ _ _ hT0) as [SP hP].
    pose proof (along_lower _ _ _ _ _ _ _ hT0 ht) as ht'.
    rewrite ec subst_inst_prod in hP, ht'.
    destruct (PCUICAlphaAdmissible.inversion_tProd hP) as [hj hC].
    pose proof (shape_rel wfΣ hNorm hInj (vass_s_sorted hj) j eD) as cD.
    pose proof (shape_sort wfΣ hNorm hInj hC l eC) as cC.
    unfold entry_chain in e. rewrite ec cD cC in e.
    destruct (inversion_App_parts hL) as [_ [_ [hf hx]]].
    destruct (annotated_typing_boundary hf) as [SU hU].
    pose proof (typing_unique wfΣ _ _ _ _ hf ht') as ch0.
    destruct (chain_product_collapse wfΣ hNorm hInj hU ch0) as [chA _].
    pose proof (chain_retype wfΣ chA hx) as hx'.
    pose proof (type_App Σ Γ a na1 _ _ _ _ x0 hj hC ht' hx') as happ.
    assert (eq : (subst s 1 C@[u]){0 := x0} = subst (x0 :: s) 0 C@[u]).
    { unfold subst1. rewrite (subst_app_simpl [x0] s 0). reflexivity. }
    rewrite eq in happ.
    destruct (annotated_typing_boundary happ) as [SC hSC].
    pose proof (along_lower _ _ _ _ _ _ _ hSC happ) as happ'.
    rewrite cC subst_inst_sort in happ'.
    pose proof (e x0 _ happ') as mid.
    destruct (chain_target_sorted wfΣ mid _ happ') as [SR hRc].
    exact (chain_trans (app_annotations_chain wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL happ')
             (chain_trans mid
                (app_annotations_chain wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRc hR))).
Qed.


(** ** The indices of a constructor's conclusion are literal

    In the context of the declaration, read at an instance, an argument at an
    entry that is neither a sort nor an arity has a type chained to a variable
    of the context or to a closed node. *)
Lemma walk_atoms {G u} : forall tel pre σ args,
  movable_tel pre tel = true ->
  (forall j lA, nth_error pre j = Some (tSort lA) ->
     ∑ x, (nth_error σ j = Some x) × (atom x = true) × whnf Σ G x) ->
  (forall m d a l, nth_error tel m = Some d -> nth_error args m = Some a ->
     ea d.(decl_type) = tSort l -> (atom a = true) × whnf Σ G a) ->
  ctx_inst (typing Σ) G args (subst_telescope σ 0 (subst_instance u tel)) ->
  forall m d a, nth_error tel m = Some d -> nth_error args m = Some a ->
    other_entry d.(decl_type) = true ->
    ∑ T X, typing Σ G a T × Chain Σ G T X × (atom X = true) × whnf Σ G X.
Proof.
  induction tel as [|d0 tel ih]; intros pre σ args hmv hpre hargs hc m d a hm ha ho.
  - destruct m; discriminate hm.
  - destruct d0 as [na [b|] ty sd]; cbn in hmv; [discriminate hmv|].
    apply andb_true_iff in hmv as [hd0 hmv].
    rewrite PCUICUnivSubst.subst_instance_cons subst_telescope_cons in hc. cbn in hc.
    depelim hc.
    rewrite -(subst_app_telescope [_] σ 0) in hc.
    match goal with H : typing _ _ ?i _ |- _ => rename H into ht end.
    destruct m as [|m]; cbn in hm, ha.
    + noconf hm. noconf ha. cbn in ho.
      match type of ht with typing _ _ ?i _ =>
        change (typing Σ G i (subst0 σ ty@[u])) in ht end.
      destruct (annotated_typing_boundary ht) as [S1 hT1].
      exists (subst0 σ ty@[u]).
      destruct (entry_movable_inv _ _ hd0)
        as [[[[l e]|[j [lA [e hj]]]]|[n [a0 [b0 [j [l [lA [e hj]]]]]]]]|[hfo hns]].
      * unfold other_entry in ho. rewrite e in ho. discriminate ho.
      * destruct (hpre _ _ hj) as [x [hx [hax hwx]]].
        exists x. repeat split; try assumption.
        pose proof (along_chain_to _ _ _ _ _ _ hT1) as c.
        rewrite (shape_rel wfΣ hNorm hInj hT1 j e) in c.
        change ((tRel j)@[u]) with (tRel j) in c.
        rewrite (subst0_rel_nth _ _ _ hx) in c. exact c.
      * unfold other_entry in ho. rewrite e in ho. discriminate ho.
      * pose proof (core_first_order hT1 hfo) as ec.
        pose proof (along_chain_to _ _ _ _ _ _ hT1) as c.
        destruct (along_typed _ _ _ _ _ _ hT1) as [S0 hcore].
        rewrite ec in c, hcore.
        destruct (ea ty) eqn:E; cbn in hfo; try discriminate hfo.
        all: match type of hfo with context [match ?l with _ => _ end] =>
               destruct l; try discriminate hfo end.
        -- cbn in c. eexists. repeat split; [exact ht|exact c|reflexivity|apply dn_whnf_ind].
        -- exfalso. cbn in hcore.
           destruct (PCUICAlphaAdmissible.inversion_tConstruct hcore)
             as (md & id & cd & wf & hdc & cu & hci).
           pose proof (type_Construct _ _ _ _ _ _ _ _ _ wf hdc cu hci) as h2.
           destruct (annotated_typing_boundary hcore) as [s0 hs0].
           refine (chain_former_atom_absurd (W := tSort S0) (X := cstr_node_type _ _ _ _ _)
                     I hs0 eq_refl _ (typing_unique wfΣ _ _ _ _ hcore h2)).
           apply dn_whnf_ind.
    + refine (ih (ea ty :: pre) (_ :: σ) _ hmv _ _ hc m d a hm ha ho).
      * intros [|j] lA hj; cbn in hj.
        -- noconf hj.
           match goal with |- context [nth_error (?i :: σ) 0] =>
             destruct (hargs 0 _ i lA eq_refl eq_refl H) as [h1 h2]; exists i end.
           repeat split; assumption.
        -- exact (hpre _ _ hj).
      * intros m0 d1 a1 l1 hm1 ha1 e1. exact (hargs (S m0) d1 a1 l1 hm1 ha1 e1).
Qed.

Lemma all_of_nth {A} (P : A -> Type) (l : list A) :
  (forall q t, nth_error l q = Some t -> P t) -> All P l.
Proof.
  induction l as [|a l ih]; intro h; constructor; [exact (h 0 a eq_refl)|].
  apply ih. intros q t e. exact (h (S q) t e).
Qed.

Lemma er_tel_assumptions pre (tel : context) :
  movable_tel pre tel = true -> context_assumptions tel = #|tel|.
Proof.
  induction tel as [|[na [b|] ty sd] tel ih] in pre |- *; cbn; auto.
  - discriminate.
  - intro h. apply andb_true_iff in h as [_ h]. now rewrite (ih _ h).
Qed.

Lemma er_params_no_let i mdecl idecl : ind_movable i mdecl idecl = true ->
  (context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|) ×
  (context_assumptions idecl.(ind_indices) = #|idecl.(ind_indices)|).
Proof.
  intro hm. pose proof (er_tel_assumptions _ _ (ind_movable_tel _ _ _ hm)) as hnl.
  rewrite context_assumptions_rev context_assumptions_app List.length_rev length_app in hnl.
  pose proof (context_assumptions_length_bound mdecl.(ind_params)) as bp.
  pose proof (context_assumptions_length_bound idecl.(ind_indices)) as bi.
  split; lia.
Qed.

Lemma cstr_indices_literal {Γ i k mdecl idecl cdecl u} :
  wf_local Σ Γ -> declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  ind_movable i mdecl idecl = true ->
  All (fun t => ea t = t) cdecl.(cstr_indices).
Proof.
  intros wfΓ hdc cu hm.
  pose proof (ind_movable_tel _ _ _ hm) as htel.
  destruct (er_params_no_let _ _ _ hm) as [hnp hni].
  unfold ind_movable in hm. destruct (eta_record idecl); [discriminate hm|].
  destruct (isCoFinite _); [discriminate hm|].
  destruct (ind_projs idecl); [|discriminate hm].
  apply andb_prop in hm as [hm hctors]. apply andb_prop in hm as [_ hoth].
  pose proof (forallb_nth_error _ _ k hctors) as hcm.
  destruct hdc as [hdi hnth]. cbn in hnth. rewrite hnth in hcm. cbn in hcm.
  pose proof (conj hdi hnth : declared_constructor Σ (i, k) mdecl idecl cdecl) as hdc.
  apply andb_prop in hcm as [_ hio].
  pose proof (conv_boundary_cstr_conclusion wfΓ hdc cu) as hc.
  set (G := Γ ,,, cstr_telescope i mdecl cdecl u) in *.
  destruct i as [kn n]. unfold cstr_concl in hc.
  cbn -[subst_instance_instance abstract_ind_instance] in hc.
  destruct (PCUICAlphaAdmissible.inversion_tInd hc) as (md' & id' & _ & hd' & cu' & hci).
  destruct (declared_inductive_inj
              (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
              (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdi)) as [e1 e2].
  subst md' id'.
  pose proof (PCUICUnivSubstitutionConv.subst_instance_id_mdecl Σ u mdecl cu) as hui.
  change (subst_instance_instance u (abstract_ind_instance mdecl) = u) in hui.
  rewrite hui in hci.
  pose proof (ctx_inst_length hci) as hlen.
  rewrite context_assumptions_rev in hlen. unfold ind_telescope in hlen.
  rewrite context_assumptions_subst_instance context_assumptions_app length_map length_app
    to_extended_list_k_length in hlen.
  unfold ind_telescope in hci. rewrite rev_subst_instance in hci.
  rewrite -(subst_telescope_empty 0
    (subst_instance u (List.rev (ind_params mdecl ,,, ind_indices idecl)))) in hci.
  assert (etel : List.rev (ind_params mdecl ,,, ind_indices idecl)
                 = List.rev (ind_params mdecl) ++ List.rev (ind_indices idecl)).
  { unfold app_context. now rewrite rev_app_distr. }
  rewrite forallb_rev in hoth || idtac.
  assert (hothr : forallb (fun d => other_entry (decl_type d)) (List.rev (ind_indices idecl)) = true).
  { rewrite forallb_rev. exact hoth. }
  apply all_of_nth. intros q t0 hq.
  pose proof (nth_error_Some_length hq) as hql.
  destruct (nth_error (List.rev (ind_indices idecl)) q) as [d|] eqn:hd.
  2:{ apply nth_error_None in hd. rewrite List.length_rev in hd. lia. }
  pose proof (forallb_nth_error _ _ q hothr) as ho. rewrite hd in ho. cbn in ho.
  assert (hmtel : nth_error (List.rev (ind_params mdecl ,,, ind_indices idecl)) (#|ind_params mdecl| + q)
                  = Some d).
  { rewrite etel nth_error_app_ge; [rewrite List.length_rev; lia|].
    rewrite List.length_rev. replace (#|ind_params mdecl| + q - #|ind_params mdecl|) with q by lia.
    exact hd. }
  assert (hargq : nth_error (map (subst_instance u)
                    (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl| ++ cstr_indices cdecl))
                    (#|ind_params mdecl| + q) = Some t0@[u]).
  { rewrite nth_error_map nth_error_app_ge; [rewrite to_extended_list_k_length; lia|].
    rewrite to_extended_list_k_length.
    replace (#|ind_params mdecl| + q - context_assumptions (ind_params mdecl)) with q by lia.
    rewrite hq. reflexivity. }
  assert (hargs : forall m0 d0 a0 l0,
            nth_error (List.rev (ind_params mdecl ,,, ind_indices idecl)) m0 = Some d0 ->
            nth_error (map (subst_instance u)
              (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl| ++ cstr_indices cdecl)) m0
              = Some a0 ->
            ea (decl_type d0) = tSort l0 -> (atom a0 = true) × whnf Σ G a0).
  { intros m0 d0 a0 l0 hm0 ha0 e0.
      destruct (Nat.ltb m0 #|ind_params mdecl|) eqn:hlt0;
        [apply Nat.ltb_lt in hlt0; rename hlt0 into hlt
        |apply Nat.ltb_ge in hlt0; rename hlt0 into hge].
      2:{ exfalso. rewrite etel nth_error_app_ge in hm0; [rewrite List.length_rev; lia|].
          pose proof (forallb_nth_error _ _ (m0 - #|List.rev (ind_params mdecl)|) hothr) as ho0.
          rewrite hm0 in ho0. cbn in ho0. unfold other_entry in ho0. rewrite e0 in ho0.
          discriminate ho0. }
      rewrite nth_error_map nth_error_app_lt in ha0; [rewrite to_extended_list_k_length; lia|].
      destruct (nth_error (to_extended_list_k (ind_params mdecl) #|cstr_args cdecl|) m0)
        as [x|] eqn:hx; [|discriminate ha0].
      cbn in ha0. noconf ha0.
      pose proof (proj1 (Forall_forall _ _)
                    (to_extended_list_k_spec (ind_params mdecl) #|cstr_args cdecl|)
                    x (nth_error_In _ _ hx)) as hspec.
      destruct x; try solve [exfalso; destruct hspec as [n1 [en _]]; discriminate en].
      assert (hb : #|cstr_args cdecl| <= n0 /\ n0 < #|cstr_args cdecl| + #|ind_params mdecl|).
      { destruct hspec as [n1 [en hb]]. noconf en. exact hb. }
      split; [reflexivity|].
      change ((tRel n0)@[u]) with (tRel n0).
      apply dn_whnf_ne. apply dn_whne_rel.
      unfold G, cstr_telescope, app_context.
      rewrite nth_error_app_lt; [len; lia|].
      rewrite nth_error_app_ge; [len; lia|].
      unfold subst_instance, subst_instance_context, map_context_su.
      rewrite nth_error_map.
      match goal with |- context [nth_error (ind_params mdecl) ?nn] =>
        destruct (nth_error (ind_params mdecl) nn) as [d2|] eqn:hd2 end.
      - pose proof (no_let_nth _ hnp _ _ hd2) as eb.
        destruct d2 as [? [?|] ? ?]; [discriminate eb|reflexivity].
      - apply nth_error_None in hd2. revert hd2. len. }
  destruct (walk_atoms (G := G) (u := u) _ [] [] _ htel
              ltac:(intros [|j] lA hj; discriminate hj) hargs hci _ _ _ hmtel hargq ho)
    as (T & X & ht & ch & hat & hw).
  pose proof (forallb_nth_error _ _ q hio) as hok. rewrite hq in hok. cbn in hok.
  unfold index_ok in hok.
  destruct (first_order #|cstr_args cdecl| (ea t0)) eqn:hfo.
  - eapply (ea_instance_fix t0 u); [|exact hfo].
    apply (no_lift_at_atom ht ch hat hw (k := #|cstr_args cdecl|)).
    rewrite erase_subst_instance (first_order_subst_instance u _ _ hfo). exact hfo.
  - cbn in hok. destruct (ea t0) eqn:E; try discriminate hok.
    rewrite -(subst_empty 0 t0@[u]) in ht.
    pose proof (atom_var_literal t0 G [] 0 u _ T X E ht ch hat hw) as el.
    rewrite !subst_empty in el.
    clear -el E. destruct t0; cbn in el; try discriminate el. symmetry; exact el.
Qed.

(** ** The agreement of two nodes, read by position *)

Lemma entry_chain_other {Γ u u' s s' ty a a'} :
  other_entry ty = true -> entry_chain Σ Γ u u' s s' ty a a' -> rconv (Σ := Σ) Γ a a'.
Proof.
  intros ho h. unfold other_entry in ho. rewrite -(ea_up_core ty) in ho.
  unfold entry_chain in h.
  destruct (up_core ty) eqn:ec; try exact h; cbn in ho; try discriminate ho.
  match type of h with match up_core ?D with _ => _ end =>
    rewrite -(ea_up_core D) in ho; destruct (up_core D); try exact h end.
  cbn in ho.
  match type of h with match up_core ?C with _ => _ end =>
    rewrite -(ea_up_core C) in ho; destruct (up_core C); try exact h end.
  cbn in ho. discriminate ho.
Qed.

Lemma args_chain_other_nth {Γ u u'} : forall tel s s' args args' m d,
  args_chain Σ Γ u u' s s' tel args args' ->
  nth_error tel m = Some d -> other_entry d.(decl_type) = true ->
  rconv (Σ := Σ) Γ (nth m args (tRel 0)) (nth m args' (tRel 0)).
Proof.
  intros tel s s' args args' m d h. induction h in m |- *; intros hm hd.
  - destruct m; discriminate hm.
  - destruct m as [|m]; cbn in hm.
    + noconf hm. exact (entry_chain_other hd e).
    + cbn [nth]. exact (IHh m hm hd).
Qed.

Lemma args_chain_other_All2 {Γ u u'} : forall tel s s' args args',
  args_chain Σ Γ u u' s s' tel args args' ->
  forallb (fun d => other_entry d.(decl_type)) tel = true ->
  All2 (rconv (Σ := Σ) Γ) args args'.
Proof.
  intros tel s s' args args' h. induction h; intro ho.
  - constructor.
  - cbn in ho. apply andb_true_iff in ho as [hd ho].
    constructor; [exact (entry_chain_other hd e)|exact (IHh ho)].
Qed.

Lemma args_chain_skip {Γ u u'} : forall tel1 tel2 s s' args args',
  args_chain Σ Γ u u' s s' (tel1 ++ tel2) args args' ->
  ∑ s1 s1', args_chain Σ Γ u u' s1 s1' tel2 (skipn #|tel1| args) (skipn #|tel1| args').
Proof.
  induction tel1 as [|d tel1 ih]; intros tel2 s s' args args' h.
  - exists s, s'. exact h.
  - cbn in h. depelim h. cbn [length skipn]. exact (ih _ _ _ _ _ h).
Qed.

Lemma args_chain_length {Γ u u'} : forall tel s s' args args',
  args_chain Σ Γ u u' s s' tel args args' -> (#|args| = #|tel|) × (#|args'| = #|tel|).
Proof.
  intros tel s s' args args' h.
  induction h as [|s s' d tel a a' args args' he h [ih ih']]; split; cbn; congruence.
Qed.

Section NodeEntries.
Context {Γ : context} {mdecl : mutual_inductive_body} {idecl : one_inductive_body}
  {u u' : Instance.t} {pars pars' idx idx' : list term}.
Context (hl : #|pars| = #|mdecl.(ind_params)|) (hl' : #|pars'| = #|mdecl.(ind_params)|)
  (hnp : context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|)
  (hni : context_assumptions idecl.(ind_indices) = #|idecl.(ind_indices)|)
  (hci : ctx_inst (typing Σ) Γ (pars ++ idx) (List.rev (ind_telescope mdecl idecl u)))
  (hch : args_chain Σ Γ u u' [] [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
           (pars ++ idx) (pars' ++ idx')).

Lemma node_entry_position m d :
  nth_error mdecl.(ind_params) m = Some d ->
  let m' := #|mdecl.(ind_params)| - S m in
  (nth_error (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))) m' = Some d) ×
  (nth m' (pars ++ idx) (tRel 0) = nth m (List.rev pars) (tRel 0)) ×
  (nth m' (pars' ++ idx') (tRel 0) = nth m (List.rev pars') (tRel 0)).
Proof using hl hl'.
  clear hnp hni hci hch. intros hm m'. pose proof (nth_error_Some_length hm) as hlt.
  subst m'.
  repeat split.
  - unfold app_context. rewrite rev_app_distr.
    rewrite (nth_error_rev _ _ hlt) in hm.
    rewrite (nth_error_app1 _ _ (nth_error_Some_length hm)). exact hm.
  - rewrite (app_nth1 pars idx (tRel 0) (n := #|ind_params mdecl| - S m) ltac:(lia)).
    rewrite (rev_nth pars (tRel 0) (n := m) ltac:(lia)) hl. reflexivity.
  - rewrite (app_nth1 pars' idx' (tRel 0) (n := #|ind_params mdecl| - S m) ltac:(lia)).
    rewrite (rev_nth pars' (tRel 0) (n := m) ltac:(lia)) hl'. reflexivity.
Qed.

Lemma node_tel_no_let :
  context_assumptions (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
  = #|List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))|.
Proof using hnp hni.
  clear hl hl' hci hch. rewrite context_assumptions_rev context_assumptions_app List.length_rev.
  unfold app_context. rewrite length_app. lia.
Qed.

Lemma node_ctx_inst :
  ctx_inst (typing Σ) Γ (pars ++ idx)
    (subst_telescope [] 0
       (subst_instance u (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))))).
Proof using hci.
  rewrite subst_telescope_empty -rev_subst_instance. exact hci.
Qed.

Lemma node_sort_chain m l :
  option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m) = Some (tSort l) ->
  Chain Σ Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0)).
Proof using hl hl' hnp hni hci hch wfΣ hNorm hInj gcc positivity_stable.
  intros hm. destruct (nth_error (ind_params mdecl) m) as [d|] eqn:ed; [|discriminate hm].
  cbn in hm. injection hm as hm.
  destruct (node_entry_position m d ed) as [hn [e e']].
  rewrite -e -e'.
  exact (args_chain_sort_nth _ _ _ _ _ _ _ _ node_tel_no_let hch node_ctx_inst hn hm).
Qed.

Lemma node_arity_chain m n0 a0 b0 j l :
  option_map (fun d => ea d.(decl_type)) (nth_error mdecl.(ind_params) m)
    = Some (tProd n0 a0 b0 (tRel j) (tSort l)) ->
  forall x0 n1 a1 b1 A1 B1 S1 n2 a2 b2 A2 B2 S2,
  typing Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0) (tSort S1) ->
  typing Σ Γ (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0) (tSort S2) ->
  Chain Σ Γ (tApp n1 a1 b1 A1 B1 (nth m (List.rev pars) (tRel 0)) x0)
    (tApp n2 a2 b2 A2 B2 (nth m (List.rev pars') (tRel 0)) x0).
Proof using hl hl' hnp hni hci hch wfΣ hNorm hInj gcc positivity_stable.
  intros hm. destruct (nth_error (ind_params mdecl) m) as [d|] eqn:ed; [|discriminate hm].
  cbn in hm. injection hm as hm.
  destruct (node_entry_position m d ed) as [hn [e e']].
  rewrite -e -e'.
  exact (args_chain_arity_nth _ _ _ _ _ _ _ _ _ _ _ _ node_tel_no_let hch node_ctx_inst hn hm).
Qed.

Lemma node_other_conv m d :
  nth_error mdecl.(ind_params) m = Some d -> other_entry d.(decl_type) = true ->
  rconv (Σ := Σ) Γ (nth m (List.rev pars) (tRel 0)) (nth m (List.rev pars') (tRel 0)).
Proof using hl hl' hch.
  intros hm hd. destruct (node_entry_position m d hm) as [hn [e e']].
  rewrite -e -e'. exact (args_chain_other_nth _ _ _ _ _ _ _ hch hn hd).
Qed.

Lemma node_indices_conv :
  forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices) = true ->
  All2 (rconv (Σ := Σ) Γ) idx idx'.
Proof using hl hl' hch.
  intro ho. pose proof hch as h0. unfold app_context in h0.
  rewrite rev_app_distr in h0.
  destruct (args_chain_skip _ _ _ _ _ _ h0) as [s1 [s1' h]].
  rewrite List.length_rev in h.
  rewrite -hl in h. rewrite skipn_all_app in h.
  rewrite hl -hl' skipn_all_app in h.
  eapply args_chain_other_All2; [exact h|]. rewrite forallb_rev. exact ho.
Qed.

Lemma node_no_index : idecl.(ind_indices) = [] -> (idx = []) × (idx' = []).
Proof using hl hl' hch.
  clear hnp hni hci. intro e. destruct (args_chain_length _ _ _ _ _ hch) as [h h'].
  unfold app_context in h, h'. rewrite e /= List.length_rev length_app in h.
  rewrite e /= List.length_rev length_app in h'.
  split; [destruct idx|destruct idx']; try reflexivity; cbn in *; lia.
Qed.

End NodeEntries.

(** One index of the constructor's conclusion, read at the two nodes. *)
Lemma index_agree {Γ mdecl u u'} {ps ps' fs : list term} {t q T} :
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv (Σ := Σ) Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  ea t = t ->
  index_ok mdecl #|fs| t = true ->
  rconv (Σ := Σ) Γ (subst0 (fs ++ ps) t@[u]) q ->
  typing Σ Γ (subst0 (fs ++ ps) t@[u]) T ->
  rconv (Σ := Σ) Γ q (subst0 (fs ++ ps') t@[u']).
Proof.
  intros hl hl' hpar elit hok hq hT. unfold index_ok in hok. rewrite elit in hok.
  destruct (first_order #|fs| t) eqn:hfo; cbn [orb] in hok.
  - rewrite -(first_order_subst_eq t fs ps ps' u u' hfo). exact (rconv_sym wfΣ hq hT).
  - destruct t; try discriminate hok.
    apply andb_true_iff in hok as [hle hd]. apply Nat.leb_le in hle.
    destruct (nth_error (ind_params mdecl) (n - #|fs|)) as [d|] eqn:ed; [|discriminate].
    pose proof (hpar _ _ ed hd) as c.
    pose proof (nth_error_Some_length ed) as hlt.
    change ((tRel n)@[u']) with (tRel n).
    change ((tRel n)@[u]) with (tRel n) in hq, hT.
    rewrite (subst0_rel_nth (fs ++ ps') n (nth (n - #|fs|) ps' (tRel 0))).
    { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
    rewrite (subst0_rel_nth (fs ++ ps) n (nth (n - #|fs|) ps (tRel 0))) in hq, hT.
    { rewrite nth_error_app_ge; [lia|]. apply nth_error_nth'. lia. }
    exact (rconv_trans wfΣ (rconv_sym wfΣ hq hT) c).
Qed.

Lemma indices_agree {Γ mdecl u u'} {ps ps' fs : list term} :
  #|ps| = #|mdecl.(ind_params)| -> #|ps'| = #|mdecl.(ind_params)| ->
  (forall m d, nth_error mdecl.(ind_params) m = Some d ->
     other_entry d.(decl_type) = true ->
     rconv (Σ := Σ) Γ (nth m ps (tRel 0)) (nth m ps' (tRel 0))) ->
  forall cidx pidx,
  All (fun t => ea t = t) cidx ->
  forallb (index_ok mdecl #|fs|) cidx = true ->
  All2 (rconv (Σ := Σ) Γ) (map (fun t => subst0 (fs ++ ps) t@[u]) cidx) pidx ->
  All (fun a => ∑ T, typing Σ Γ a T) (map (fun t => subst0 (fs ++ ps) t@[u]) cidx) ->
  All2 (rconv (Σ := Σ) Γ) pidx (map (fun t => subst0 (fs ++ ps') t@[u']) cidx).
Proof.
  intros hl hl' hpar.
  induction cidx as [|t cidx ih]; intros pidx hlit hok h2 hty; cbn in *.
  - depelim h2. constructor.
  - apply andb_true_iff in hok as [ht hok]. depelim h2. depelim hty. depelim hlit.
    destruct s as [T hT].
    constructor; [exact (index_agree hl hl' hpar e ht r hT)|exact (ih _ hlit hok h2 hty)].
Qed.

Lemma fields_ok_assumptions own i mdecl : forall tel k,
  fields_ok own i mdecl k tel = true -> context_assumptions tel = #|tel|.
Proof.
  induction tel as [|[na [b|] ty sd] tel ih]; intros k; cbn; auto.
  - discriminate.
  - intro h. apply andb_true_iff in h as [_ h]. now rewrite (ih _ h).
Qed.

(** ** The constructor at the other node, under the erased test *)
Lemma ctor_align_parts {Γ i k mdecl idecl cdecl u u'} {pars pars' fields idx' : list term} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  ind_movable i mdecl idecl = true ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  #|pars| = #|mdecl.(ind_params)| -> #|pars'| = #|mdecl.(ind_params)| ->
  let cidx := cstr_node_indices i mdecl cdecl u (pars ++ fields) in
  let nidx := cstr_node_indices i mdecl cdecl u' (pars' ++ fields) in
  args_chain Σ Γ u u' [] [] (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)))
    (pars ++ cidx) (pars' ++ idx') ->
  Chain Σ Γ (tInd i u (pars ++ cidx)) (tInd i u' (pars' ++ idx')) ->
  ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u' mdecl.(ind_params))) ->
  ctx_inst (typing Σ) Γ (pars ++ fields) (List.rev (cstr_telescope i mdecl cdecl u)) ->
  All (fun a => ∑ T, typing Σ Γ a T) cidx ->
  ctx_inst (typing Σ) Γ (pars' ++ fields) (List.rev (cstr_telescope i mdecl cdecl u'))
  × typing Σ Γ (tConstruct i k u' (pars' ++ fields)) (tInd i u' (pars' ++ nidx))
  × All2 (rconv (Σ := Σ) Γ) idx' nidx.
Proof.
  intros wfΓ hdc hm cu cu' hl hl' cidx nidx hch chn hp hcw hty.
  pose proof (cstr_indices_literal wfΓ hdc cu hm) as hlit.
  destruct (er_params_no_let _ _ _ hm) as [hnp hni].
  unfold ind_movable in hm. destruct (eta_record idecl); [discriminate hm|].
  destruct (isCoFinite _); [discriminate hm|].
  destruct (ind_projs idecl); [|discriminate hm].
  apply andb_prop in hm as [hm hctors]. apply andb_prop in hm as [_ hoth].
  pose proof (forallb_nth_error _ _ k hctors) as hcm.
  destruct hdc as [hdi hnth]. cbn in hnth. rewrite hnth in hcm. cbn in hcm.
  pose proof (conj hdi hnth : declared_constructor Σ (i, k) mdecl idecl cdecl) as hdc.
  apply andb_prop in hcm as [hfo hio].
  pose proof (fields_ok_assumptions _ _ _ _ _ hfo) as hna.
  rewrite context_assumptions_rev List.length_rev in hna.
  assert (hfl : #|fields| = #|cdecl.(cstr_args)|).
  { pose proof (ctx_inst_length hcw) as e.
    rewrite context_assumptions_rev in e. unfold cstr_telescope in e.
    rewrite context_assumptions_app !context_assumptions_subst_instance length_app in e.
    lia. }
  assert (hci : ctx_inst (typing Σ) Γ (pars ++ cidx) (List.rev (ind_telescope mdecl idecl u))).
  { pose proof (type_Construct _ _ _ _ _ _ _ _ _ wfΓ hdc cu hcw) as h0.
    unfold cstr_node_type in h0. rewrite hnp -hl firstn_app_left in h0; [reflexivity|].
    destruct (annotated_typing_boundary h0) as [S0 hS].
    destruct (PCUICAlphaAdmissible.inversion_tInd hS) as (md' & id' & _ & hd' & _ & hci).
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hd')
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) hdi)) as [e1 e2].
    subst md' id'. exact hci. }
  assert (hwalk : ctx_inst (typing Σ) Γ (pars' ++ fields)
                    (List.rev (cstr_telescope i mdecl cdecl u'))).
  { refine (ctor_walk_retype wfΓ hdc hnp cu cu' hl hl' _ _ _ hfo hp hcw).
    - exact (node_sort_chain hl hl' hnp hni hci hch).
    - exact (node_arity_chain hl hl' hnp hni hci hch).
    - intro ho. pose proof ho as ho'. unfold own_params in ho'.
      assert (ei : idecl.(ind_indices) = []).
      { destruct idecl.(ind_indices); [reflexivity|discriminate ho']. }
      destruct (node_no_index hl hl' hch ei) as [e e'].
      rewrite e e' !app_nil_r in chn.
      unfold ind_telescope in hci. rewrite ei e app_nil_r in hci.
      split; [exact ho|split; [exact hci|exact chn]]. }
  split; [exact hwalk|]. split.
  - pose proof (type_Construct _ _ _ _ _ _ _ _ _ wfΓ hdc cu' hwalk) as h.
    unfold cstr_node_type in h. rewrite hnp -hl' firstn_app_left in h; [reflexivity|].
    exact h.
  - subst cidx nidx. rewrite (cstr_node_indices_no_let _ _ _ _ _ _ hnp hna).
    rewrite (cstr_node_indices_no_let _ _ _ _ _ _ hnp hna) in hch, hty.
    refine (indices_agree (ps := List.rev pars) (ps' := List.rev pars')
              (fs := List.rev fields) _ _ _ _ _ hlit _ _ hty).
    + now len.
    + now len.
    + intros m d. exact (node_other_conv hl hl' hch m d).
    + rewrite List.length_rev hfl. exact hio.
    + exact (node_indices_conv hl hl' hch hoth).
Qed.

(** What the sites read off the movability of a cumulative block. *)
Lemma ind_var_no_let i mdecl idecl v :
  ind_var i mdecl idecl = Some v ->
  context_assumptions mdecl.(ind_params) = #|mdecl.(ind_params)|.
Proof using wfΣ.
  intro hv. destruct (ind_var_movable _ _ _ _ hv) as [hm _].
  exact (er_params_no_let _ _ _ hm).1.
Qed.

Lemma ind_var_other_indices i mdecl idecl v :
  ind_var i mdecl idecl = Some v ->
  forallb (fun d => other_entry d.(decl_type)) idecl.(ind_indices) = true.
Proof using wfΣ.
  intro hv. destruct (ind_var_movable _ _ _ _ hv) as [hm _].
  unfold ind_movable in hm. destruct (eta_record idecl); [discriminate hm|].
  destruct (isCoFinite _); [discriminate hm|].
  destruct (ind_projs idecl); [|discriminate hm].
  repeat (apply andb_prop in hm as [hm ?]). assumption.
Qed.

End ErasedFieldRetyping.
End AbstractPositivity.
