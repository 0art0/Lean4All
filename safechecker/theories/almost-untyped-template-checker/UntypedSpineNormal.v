(* Distributed under the terms of the MIT license. *)
(** * Plain spines (TO_REVIEW.md, note 99)

    [trans] erases an arity lift, so the application spine of an annotated
    term may be interrupted by lifts that its translation does not show.  A
    spine is plain when its head is not an arity lift.  Every typed term is
    convertible, by the push of an applied arity lift, to a term with the
    same translation whose core below the root lifts has a plain spine. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICConversionBoundary PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICChainCollapse.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity
  PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionSimulations TemplateConversionSplitNeutrals.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TypingCertificates.
Import TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.

(** The head of an application spine. *)
Fixpoint app_head (t : term) : term :=
  match t with
  | tApp _ _ _ _ _ f _ => app_head f
  | _ => t
  end.

(** A term is plain when the head of its spine is not an arity lift. *)
Definition plain (t : term) : Prop :=
  match app_head t with tUpA _ _ _ => False | _ => True end.

(** A source is plain when it is plain below its sort lifts. *)
Definition spine_plain (t : term) : Prop := plain (strip_up t).

Lemma strip_up_strip_lifts t : strip_up (strip_lifts t) = strip_lifts t.
Proof.
  pose proof (strip_lifts_unlifted t) as h.
  destruct (strip_lifts t); try reflexivity. contradiction.
Qed.

Lemma strip_lifts_up_at T s' t : strip_lifts (up_at T s' t) = strip_lifts t.
Proof. destruct T; reflexivity. Qed.

Section SpineNormal.
Context {pc : PositivityCriterion} {pst : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ).

(** A lift at an arity is congruent for conversion. *)
Lemma up_at_comparison_sound {Γ P s' t t' T} :
  typing Σ Γ (up_at P s' t) T ->
  (forall U, typing Σ Γ t U -> convSpec0 typing Σ Γ t t' U) ->
  convSpec0 typing Σ Γ (up_at P s' t) (up_at P s' t') T.
Proof.
  destruct P; cbn [up_at]; intros ht ih;
    first [exact (ComputationalSoundness.up_step_comparison_sound wfΣ ht ih)
          |exact (ComputationalSoundness.upA_step_comparison_sound wfΣ ht ih)].
Qed.

(** The body of a typed lift is typed. *)
Lemma up_at_inner_typed {Γ P s' t T} :
  typing Σ Γ (up_at P s' t) T -> ∑ U, typing Σ Γ t U.
Proof.
  destruct P; cbn [up_at]; intros ht;
    first [exact (_; (inversion_tUp ht).1)
          |destruct (ComputationalSoundness.inversion_tUpA_parts ht)
             as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _); exact (_; hf)].
Qed.

(** The core below the root lifts of a typed term is typed. *)
Lemma strip_lifts_typing {Γ t T} : typing Σ Γ t T -> ∑ T', typing Σ Γ (strip_lifts t) T'.
Proof.
 induction t in T |- *; intros typed; try exact (T; typed).
 - cbn [strip_lifts]. exact (IHt _ (fst (inversion_tUp typed))).
 - cbn [strip_lifts].
   destruct (ComputationalSoundness.inversion_tUpA_parts typed)
     as (na & sA & sB & A & B & s & sT & sU & eT & hf & _).
   exact (IHt2 _ hf).
Qed.

(** A sort lift does not have a product type. *)
Lemma up_not_prod {Γ s s' X na sA sB A B} :
  typing Σ Γ (tUp s s' X) (tProd na sA sB A B) -> False.
Proof.
  intro h. destruct (inversion_tUp h) as [hX [w l]].
  pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ h (type_Up _ _ _ _ _ hX w l)).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h) as [r hr].
  pose proof (la := PCUICChainCollapse.chain_lagree wfΣ hNorm hInj hr
    ltac:(apply TypingCertificates.dn_whnf_prod) ltac:(apply TypingCertificates.dn_whnf_sort) ch).
  depelim la; cbn in *; discriminate.
Qed.

(** An application of a function whose core is plain is convertible to a
    term whose core is plain: the lifts at the root of the function are
    pushed to the root of the application. *)
Lemma push_root_lifts g :
  plain (strip_lifts g) ->
  forall Γ na sA sB A B a T,
  typing Σ Γ (tApp na sA sB A B g a) T ->
  ∑ r, (trans r = trans (tApp na sA sB A B g a))
     × convSpec0 typing Σ Γ (tApp na sA sB A B g a) r T
     × plain (strip_lifts r).
Proof.
  induction g; intros pl Γ na0 sA0 sB0 A0 B0 a0 T0 ht.
  all: try solve [eexists; split; [reflexivity|split; [apply conv_Refl; exact ht|exact pl]]].
  - exfalso. destruct (inversion_tApp ht) as (_ & _ & hf & _). exact (up_not_prod hf).
  - destruct (inversion_tApp ht) as (_ & _ & hf & _).
    destruct (ComputationalSoundness.inversion_tUpA_parts hf)
      as (na' & sA' & sB' & A' & B' & s & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
    subst g1.
    pose proof (push := ComputationalSoundness.upA_beta_step_comparison_sound wfΣ hNorm hInj hc ht).
    pose proof (hr := (conv_typing wfΣ _ _ _ _ push).2).
    destruct (up_at_inner_typed hr) as [U hin].
    destruct (IHg2 pl _ _ _ _ _ _ _ _ hin) as (r & er & cr & pr).
    exists (up_at (B' {0 := a0}) s' r). split; [|split].
    + rw TemplateConversionSimulations.TemplateConversionReduction.trans_up_at er. reflexivity.
    + eapply conv_Trans; [exact (PCUICClosedTyp.typing_closed_context ht)|exact push|].
      apply (up_at_comparison_sound hr). intros U' hU'. exact (conversion_retype wfΣ cr hU').
    + rw strip_lifts_up_at. exact pr.
Qed.

(** Spine normalisation: every typed term is convertible to a term with the
    same translation whose core below the root lifts is plain. *)
Theorem spine_normal t : forall Γ T, typing Σ Γ t T ->
  ∑ r, (trans r = trans t) × convSpec0 typing Σ Γ t r T × plain (strip_lifts r).
Proof.
  induction t; intros Γ T0 ht.
  all: try solve [eexists; split; [reflexivity|split; [apply conv_Refl; exact ht|exact I]]].
  - destruct (inversion_tUp ht) as [hX [w l]].
    destruct (IHt _ _ hX) as (r & er & cr & pr).
    exists (tUp s s' r). split; [exact er|split; [|exact pr]].
    apply (ComputationalSoundness.up_step_comparison_sound wfΣ ht).
    intros U hU. exact (conversion_retype wfΣ cr hU).
  - destruct (inversion_tApp ht) as (_ & _ & hf & _).
    destruct (IHt3 _ _ hf) as (f' & ef & cf' & pf).
    pose proof (step := ComputationalSoundness.app_head_comparison_sound wfΣ ht cf').
    pose proof (hr := (conv_typing wfΣ _ _ _ _ step).2).
    destruct (push_root_lifts f' pf _ _ _ _ _ _ _ _ hr) as (r & er & cr & pr).
    exists r. split; [|split; [|exact pr]].
    + rw er. cbn [trans]. rw ef. reflexivity.
    + eapply conv_Trans; [exact (PCUICClosedTyp.typing_closed_context ht)|exact step|exact cr].
  - destruct (ComputationalSoundness.inversion_tUpA_parts ht)
      as (na' & sA' & sB' & A' & B' & s & sT & sU & eP & hg & hP & hc & ws' & ls & hU).
    destruct (IHt2 _ _ hg) as (r & er & cr & pr).
    exists (tUpA t1 s' r). split; [exact er|split; [|exact pr]].
    apply (ComputationalSoundness.upA_step_comparison_sound wfΣ ht).
    intros U hU'. exact (conversion_retype wfΣ cr hU').
Qed.

End SpineNormal.
