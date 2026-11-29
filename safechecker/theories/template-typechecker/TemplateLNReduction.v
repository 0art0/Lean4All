(* Distributed under the terms of the MIT license. *)
(** Annotated PCUIC step witnesses for the LN binder core. This is a
    correspondence boundary for already typed source terms, not an inference
    algorithm or a theorem reifying arbitrary LN syntax. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNClosing
  TemplateLNContexts TemplateLNTyping TemplateConversionFoundations.
Import ListNotations.

Module TemplateLNReduction.
Module L := TemplateLN.
Module C := TemplateLNContexts.
Import TemplateLNClosing TemplateConversionFoundations.TemplateConversionTranslation.

Section ReferenceSteps.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}.
Context {Sigma : global_env_ext} (wfSigma : wf Sigma).

Record annotated_step (delta : C.context) (Gamma : context)
  (before after : L.term) (source carrier : term) : Type := AnnotatedStep {
  destination : term;
  source_typed : Sigma ⨾ Gamma ⊢ source : carrier;
  destination_typed : Sigma ⨾ Gamma ⊢ destination : carrier;
  step_converted : Sigma ⨾ Gamma ⊢ source ≡ destination : carrier;
  source_erasure : trans source = L.close (C.assignment delta) before;
  destination_erasure : trans destination = L.close (C.assignment delta) after
}.

Lemma annotated_beta delta Gamma na lnA body value A B b a sA sB :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  lift_typing typing Sigma Gamma (j_vass_s na A sA) ->
  Sigma ⨾ Gamma ,, vass na sA A ⊢ B : tSort sB ->
  Sigma ⨾ Gamma ,, vass na sA A ⊢ b : B ->
  Sigma ⨾ Gamma ⊢ a : A ->
  trans A = L.close (C.assignment delta) lnA ->
  trans b = L.close_at 1 (C.assignment delta) body ->
  trans a = L.close (C.assignment delta) value ->
  L.locally_closed value ->
  annotated_step delta Gamma
    (L.app (L.lam na lnA body) [value]) (L.instantiate [value] body)
    (tApp na sA sB A B (tLambda na sA sB A B b) a) (B {0 := a}).
Proof.
  intros realization domain codomain typed argument erasedA erasedb eraseda closed.
  assert (converted : Sigma ⨾ Gamma ⊢
    tApp na sA sB A B (tLambda na sA sB A B b) a ≡ b {0 := a} : B {0 := a}).
  { apply conv_beta; try assumption. apply type_Lambda; assumption. }
  pose proof (conv_typing wfSigma Gamma _ _ _ converted) as boundary.
  refine {| destination := b {0 := a}; source_typed := fst boundary;
    destination_typed := snd boundary; step_converted := converted |}.
  - cbn [trans L.close L.close_at]. now rewrite erasedA, erasedb, eraseda.
  - change (trans (subst [a] 0 b) = L.close (C.assignment delta) (L.instantiate [value] body)).
    rewrite TemplateConversionTranslation.trans_subst. cbn [map]. rewrite erasedb, eraseda.
    symmetry. now apply close_single_substitution.
Qed.

Lemma annotated_zeta delta Gamma na lnA body value A B b a sA sB :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  lift_typing typing Sigma Gamma
    (Judge (Some a) A (Some sA) (Some na.(binder_relevance))) ->
  Sigma ⨾ Gamma ,, vdef na sA a A ⊢ b : B ->
  Sigma ⨾ Gamma ,, vdef na sA a A ⊢ B : tSort sB ->
  trans A = L.close (C.assignment delta) lnA ->
  trans b = L.close_at 1 (C.assignment delta) body ->
  trans a = L.close (C.assignment delta) value ->
  L.locally_closed value ->
  annotated_step delta Gamma
    (L.letin na value lnA body) (L.instantiate [value] body)
    (tLetIn na sA a A b B) (B {0 := a}).
Proof.
  intros realization declaration typed codomain erasedA erasedb eraseda closed.
  assert (converted : Sigma ⨾ Gamma ⊢ tLetIn na sA a A b B ≡ b {0 := a} : B {0 := a}).
  { eapply conv_zeta; eassumption. }
  pose proof (conv_typing wfSigma Gamma _ _ _ converted) as boundary.
  refine {| destination := b {0 := a}; source_typed := fst boundary;
    destination_typed := snd boundary; step_converted := converted |}.
  - cbn [trans L.close L.close_at]. now rewrite erasedA, erasedb, eraseda.
  - change (trans (subst [a] 0 b) = L.close (C.assignment delta) (L.instantiate [value] body)).
    rewrite TemplateConversionTranslation.trans_subst. cbn [map]. rewrite erasedb, eraseda.
    symmetry. now apply close_single_substitution.
Qed.

(** Opening a local definition uses actual lookup/body evidence and preserves
    its annotated declared type. No SProp scrutinee or proof is evaluated. *)
Lemma annotated_local_delta delta Gamma x n d decl b after :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.lookup x delta = Some (n,d) ->
  nth_error Gamma n = Some decl -> decl.(decl_body) = Some b ->
  decl.(decl_name).(binder_relevance) = Relevant ->
  trans (lift0 (S n) b) = L.close (C.assignment delta) after ->
  annotated_step delta Gamma (L.fvar x) after
    (tRel n) (lift0 (S n) decl.(decl_type)).
Proof.
  intros realization selected found defined relevance erased.
  pose proof (TemplateLNTyping.free_definition_conversion Sigma delta Gamma x n d
    decl b realization selected found defined) as converted.
  pose proof (conv_typing wfSigma Gamma _ _ _ converted) as boundary.
  refine {| destination := lift0 (S n) b; source_typed := fst boundary;
    destination_typed := snd boundary; step_converted := converted;
    destination_erasure := erased |}.
  change (Ast.tRel n = Ast.tRel (C.position x delta)).
  destruct (C.lookup_position x delta n d selected) as [offset _]. now rewrite offset.
Qed.

(** At the newest definition the reduct is exactly the stored LN value.
    Freshness/support justify its one-binder closing shift. *)
Lemma annotated_newest_definition delta Gamma x na value A a sourceA s :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  ~ In x (C.names delta) -> C.valid delta A -> C.valid delta value ->
  trans sourceA = L.close (C.assignment delta) A ->
  trans a = L.close (C.assignment delta) value ->
  Sigma ⨾ Gamma ⊢ sourceA : tSort s ->
  relevance_of_sort s = na.(binder_relevance) ->
  na.(binder_relevance) = Relevant -> Sigma ⨾ Gamma ⊢ a : sourceA ->
  annotated_step (C.Decl x na (Some value) A :: delta)
    (vdef na s a sourceA :: Gamma) (L.fvar x) value
    (tRel 0) (lift0 1 sourceA).
Proof.
  intros realization unused HA Hv erasedA eraseda sorted relevance relevant typed.
  eapply annotated_local_delta with
    (d := C.Decl x na (Some value) A) (decl := vdef na s a sourceA) (b := a).
  - eapply TemplateLNTyping.realizes_definition; eassumption.
  - cbn [C.lookup C.name]. now rewrite Pos.eqb_refl.
  - reflexivity.
  - reflexivity.
  - exact relevant.
  - rewrite trans_lift, eraseda. symmetry.
    now apply C.close_context_extension.
Qed.


(** Lookup can expose the original LN value of any relevant definition,
    including one below newer dependent declarations. *)
Lemma annotated_stored_definition delta Gamma x n d value :
  TemplateLNTyping.realizes Sigma delta Gamma ->
  C.lookup x delta = Some (n,d) -> C.body d = Some value ->
  (C.binder d).(binder_relevance) = Relevant ->
  { decl : context_decl &
    (nth_error Gamma n = Some decl) *
    annotated_step delta Gamma (L.fvar x) value
      (tRel n) (lift0 (S n) decl.(decl_type)) }%type.
Proof.
  intros realization selected stored relevant.
  destruct (TemplateLNTyping.realizes_lookup Sigma delta Gamma x n d realization selected)
    as [decl [found binder]].
  destruct (TemplateLNTyping.free_definition_stored_body Sigma delta Gamma x n d decl
    value realization selected found stored) as [b [defined erased]].
  exists decl. split; [exact found|].
  eapply annotated_local_delta; try eassumption. now rewrite binder.
Qed.

End ReferenceSteps.
End TemplateLNReduction.
