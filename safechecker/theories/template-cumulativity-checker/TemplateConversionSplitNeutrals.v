From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionBackend TemplateConversionTwoContexts.
From Stdlib Require Import ssreflect ssrbool.
Ltac template_backend_unfold_in backend hyp :=
 lazymatch type of hyp with
 | ?run (?step ?q) ?result =>
     change (PartialFixpoint.orec_returns (@template_split_body _ _ backend)
       (@template_split_body _ _ backend q) result) in hyp;
     rw (@template_split_body_step _ _ backend q eq_refl) in hyp
 end.
(* Distributed under the terms of the MIT license. *)
(** The two-context checker: neutrals, readers, spines and applications.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionShortcutSoundness] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionSimulations TemplateConversionVerdicts.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require TemplateConversionPartial PCUICConversionCongruence.
From Stdlib Require ssreflect ssrbool.
Module TemplateConversionShortcutSoundness.
Arguments existT {A P}.
(** Sound finite equality and surface-reduction probes on established inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICConversionBoundary.
Import PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionReduction TemplateConversionVerdicts.TemplateConversionErasureCoherence TemplateSyntaxEquality TemplateConversionPartial PCUICConversionCongruence.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The nonrecursive prefix of [template_partial_shortcut]. *)
Definition template_partial_probe (x y : Ast.term) : bool :=
 if TemplateSyntaxEquality.eqb_template_term x y then true else
 match template_surface_step x, template_surface_step y with
 | Some x', Some y' =>
     TemplateSyntaxEquality.eqb_template_term x' y || TemplateSyntaxEquality.eqb_template_term x y' || TemplateSyntaxEquality.eqb_template_term x' y'
 | Some x', None => TemplateSyntaxEquality.eqb_template_term x' y
 | None, Some y' => TemplateSyntaxEquality.eqb_template_term x y'
 | None, None => false
 end.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The probe gives a join: each side converts at its own type, in its own
    context, to a term whose translation is the other's, and terms with
    equal translations have equal erasures. *)
Theorem template_partial_probe_sound Γ Γ' t u
 (accepted : template_partial_probe (trans t) (trans u) = true) :
 TemplateConversionSimulations.TemplateConversionJoin.template_erased_join Σ Γ Γ' t u.
Proof.
 intros A B left right.
 assert (close : forall a b, convSpec0 typing Σ Γ  t a A -> convSpec0 typing Σ Γ'  u b B ->
   trans a = trans b ->
   ∥ ∑ t' u', convSpec0 typing Σ Γ  t t' A × convSpec0 typing Σ Γ'  u u' B ×
     (PCUICEraseAnnotations.erase_annotations t' = PCUICEraseAnnotations.erase_annotations u') ∥).
 { intros a b ca cb same. apply sq. exists a, b. split; [exact ca|split; [exact cb|]].
   exact (template_erasure_agreement wfΣ hInj hNorm a b Γ Γ' A B same
     (conv_typing wfΣ _  _ _ _ ca).2 (conv_typing wfΣ _  _ _ _ cb).2). }
 unfold template_partial_probe in accepted.
 destruct (TemplateSyntaxEquality.eqb_template_term (trans t) (trans u)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   apply (close t u); [apply conv_Refl; exact left|apply conv_Refl; exact right|exact same].
 - destruct (template_surface_step (trans t)) as [x|] eqn:left_step;
     destruct (template_surface_step (trans u)) as [y|] eqn:right_step; try discriminate accepted.
   + destruct (template_surface_step_sound wfΣ hInj hNorm left left_step) as [a [erasedL stepL]].
     destruct (template_surface_step_sound wfΣ hInj hNorm right right_step) as [b [erasedR stepR]].
     apply orb_true_iff in accepted as [one|both].
     * apply orb_true_iff in one as [onlyL|onlyR].
       -- apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in onlyL.
          apply (close a u); [exact stepL|apply conv_Refl; exact right|]. now rw erasedL.
       -- apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in onlyR.
          apply (close t b); [apply conv_Refl; exact left|exact stepR|]. now rw erasedR.
     * apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in both.
       apply (close a b); [exact stepL|exact stepR|]. now rw erasedL erasedR.
   + destruct (template_surface_step_sound wfΣ hInj hNorm left left_step) as [a [erasedL stepL]].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in accepted.
     apply (close a u); [exact stepL|apply conv_Refl; exact right|]. now rw erasedL.
   + destruct (template_surface_step_sound wfΣ hInj hNorm right right_step) as [b [erasedR stepR]].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in accepted.
     apply (close t b); [apply conv_Refl; exact left|exact stepR|]. now rw erasedR.
Qed.
End Soundness.
End TemplateConversionShortcutSoundness.

(** * [TemplateConversionShortcutStructure] *)
From MetaRocq.Template Require AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require TemplateConversionFoundations.
From Stdlib Require Lia.
From Equations Require Equations.
Module TemplateConversionShortcutStructure.
Arguments existT {A P}.
(** Structural components of the total Template shortcut. *)
Import utils.
Import config BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversion TemplateSyntaxEquality TemplateConversionPartial TemplateConversionShortcutSoundness TemplateConversionVerdicts.TemplateConversionErasureCoherence TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionSimulations.TemplateConversionReduction TemplateConversionSimulations.TemplateConversionSyntactic TemplateConversionSimulations.TemplateConversionSpine.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Definition template_partial_structure (x y : Ast.term) : bool :=
  match x, y with
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m &&& lazy_forallb2 template_partial_shortcut xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' &&& template_partial_shortcut t t' &&& template_partial_shortcut A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut A A' &&& template_partial_shortcut B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na.(binder_relevance) na'.(binder_relevance) &&& template_partial_shortcut b b' &&& template_partial_shortcut A A' &&& template_partial_shortcut t t'
  | tApp f args, tApp f' args' =>
      template_partial_shortcut f f' &&& lazy_forallb2 template_partial_shortcut args args'
  | tConst c u, tConst c' u' => eqb c c' &&& eqb u u'
  | tInd i u, tInd i' u' => eqb i i' &&& eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' &&& eqb k k' &&& eqb u u'
  | tProj pr c, tProj pr' c' => eqb pr pr' &&& template_partial_shortcut c c'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tStr n p x, tStr n' p' x' => eqb n n' &&& eqb p p' &&& template_partial_shortcut x x'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' &&& lazy_forallb2 template_partial_shortcut xs xs' &&
      template_partial_shortcut d d' &&& template_partial_shortcut A A'
  | _, _ => false
  end.

Lemma template_partial_shortcut_structure x y :
 template_partial_shortcut x y =
 if template_partial_probe x y then true else template_partial_structure x y.
Proof.
 unfold template_partial_probe. destruct x; cbn [template_partial_shortcut template_partial_structure];
 fold template_partial_shortcut; destruct (TemplateSyntaxEquality.eqb_template_term _ _); reflexivity.
Qed.

Lemma template_partial_structure_accepts x y
 (structural : template_partial_structure x y = true) : template_partial_shortcut x y = true.
Proof. rw template_partial_shortcut_structure. destruct (template_partial_probe x y); assumption || reflexivity. Qed.

Lemma template_partial_shortcut_structural x y
 (probe : template_partial_probe x y = false)
 (accepted : template_partial_shortcut x y = true) : template_partial_structure x y = true.
Proof. now rw template_partial_shortcut_structure probe in accepted. Qed.

Lemma template_partial_structure_mkApps h g xs ys
 (left : Ast.isApp h = false) (right : Ast.isApp g = false)
 (heads : template_partial_shortcut h g = true)
 (args : All2 (fun x y => Box (template_partial_shortcut x y = true)) xs ys) :
 template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys) = true.
Proof.
 destruct args; [exact heads|].
 apply template_partial_structure_accepts.
 destruct h; try discriminate left; destruct g; try discriminate right;
 cbn [Ast.mkApps template_partial_structure]; rw heads;
 rw lazy_forallb2_forallb2; apply All2_forallb2; constructor; assumption.
Qed.

Lemma template_nonempty_mkApps f xs (head : Ast.isApp f = false) (args : xs <> []) :
 Ast.mkApps f xs = Ast.tApp f xs.
Proof. destruct xs; [contradiction|]. destruct f; try reflexivity; discriminate head. Qed.

Lemma template_partial_structure_application h g xs ys
 (accepted : template_partial_structure (Ast.tApp h xs) (Ast.tApp g ys) = true) :
 ProofProduct (template_partial_shortcut h g = true)
   (All2 (fun a b => Box (template_partial_shortcut a b = true)) xs ys).
Proof.
 cbn [template_partial_structure] in accepted.
 destruct (template_partial_shortcut h g) eqn:heads; [|discriminate accepted].
 split; [reflexivity|]. rw lazy_forallb2_forallb2 in accepted. now apply forallb2_All2.
Qed.

Lemma template_partial_structure_last f g a b
 (left : template_flat_application f) (right : template_flat_application g)
 (accepted : template_partial_structure (Ast.mkApps f [a]) (Ast.mkApps g [b]) = true) :
 template_partial_shortcut f g = true /\ template_partial_shortcut a b = true.
Proof.
 destruct (template_flat_decomposition f left) as [headL shapeL].
 destruct (template_flat_decomposition g right) as [headR shapeR].
 destruct (AstUtils.decompose_app f) as [h xs] eqn:df.
 destruct (AstUtils.decompose_app g) as [k ys] eqn:dg.
 cbn [fst snd] in headL, headR, shapeL, shapeR.
 rw shapeL shapeR !AstUtils.mkApps_app in accepted.
 rw (template_nonempty_mkApps h (xs ++ [a]) headL ltac:(intro e; apply app_eq_nil in e as [e bad]; discriminate bad))
    (template_nonempty_mkApps k (ys ++ [b]) headR ltac:(intro e; apply app_eq_nil in e as [e bad]; discriminate bad)) in accepted.
 destruct (template_partial_structure_application _ _ _ _ accepted) as [heads arguments].
 assert (lengths : #|xs| = #|ys|).
 { pose proof (All2_length arguments). rw !length_app /= in H. lia. }
 destruct (All2_app_inv _ _ _ _ _ _ _ lengths arguments) as [prefix tail].
 split.
 - rw shapeL shapeR. exact (template_partial_structure_mkApps _ _ _ _ headL headR heads prefix).
 - depelim tail. now apply unbox.
Qed.

Lemma template_partial_global_origin reverse x g
 (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_shortcut g x else template_partial_shortcut x g) = true) :
 template_global_head x = true \/
 exists reduced, template_surface_step x = Some reduced /\ template_global_head reduced = true.
Proof.
 assert (stopped : template_surface_step g = None).
 { destruct g; try discriminate global; reflexivity. }
 destruct reverse; rw template_partial_shortcut_structure in accepted;
 destruct (template_partial_probe _ _) eqn:probe.
 - unfold template_partial_probe in probe. rw stopped in probe.
   destruct (TemplateSyntaxEquality.eqb_template_term g x) eqn:same.
   + apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same. subst x. now left.
   + destruct (template_surface_step x) as [reduced|] eqn:reduction; [|discriminate probe].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in probe. subst reduced.
     right. exists g. now split.
 - destruct g; try discriminate global; destruct x;
     cbn [template_partial_structure] in accepted; try discriminate accepted;
     left; reflexivity.
 - unfold template_partial_probe in probe. rw stopped in probe.
   destruct (TemplateSyntaxEquality.eqb_template_term x g) eqn:same.
   + apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same. subst x. now left.
   + destruct (template_surface_step x) as [reduced|] eqn:reduction; [|discriminate probe].
     apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in probe. subst reduced.
     right. exists g. now split.
 - destruct g; try discriminate global; destruct x;
     cbn [template_partial_structure] in accepted; try discriminate accepted;
     left; reflexivity.
Qed.

Lemma template_partial_structure_tag x y
 (accepted : template_partial_structure x y = true) :
 template_syntactic_tag x = template_syntactic_tag y.
Proof. destruct x, y; cbn [template_partial_structure] in accepted; try discriminate accepted; reflexivity. Qed.

Lemma template_nonempty_mkApps_tag f xs (nonempty : xs <> []) :
 template_syntactic_tag (Ast.mkApps f xs) = 8.
Proof. destruct xs; [contradiction|]. destruct f; reflexivity. Qed.
End TemplateConversionShortcutStructure.

(** * [TemplateConversionTwoContextsNeutral] *)
From MetaRocq.SafeChecker Require TemplateConversionPartialProofs TemplateConversionPrincipalReaders PCUICCertifiedComparisonOrder TemplateConversionTwoContexts.
From MetaRocq.Utils Require PartialFixpoint.
From Partial Require Partial PFix.
Module TemplateConversionTwoContextsNeutral.
Arguments existT {A P}.
(** Neutral projections retain both source contexts and descend through
    their original scrutinee certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder PCUICCertifiedComparisonOrder TemplateConversionTwoContexts PartialFixpoint.
Import Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_neutral_shortcut Γ Δ t u
 (shortcut : template_partial_shortcut t u = true) :
 graph body (split_neutral Γ Δ t u) (Some true).
Proof.
 apply (orec_returns_graph body (split_neutral Γ Δ t u)); try template_split_unfold backend.
 try template_split_unfold backend.
 change (orec_returns body (TemplateSplit.neutral_step declarations universes Γ Δ t u) (Some true)).
 unfold TemplateSplit.neutral_step. rw shortcut. constructor.
Qed.
End Graphs.
End TemplateConversionTwoContextsNeutral.

(** * [TemplateConversionTwoContextsProgress] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require TemplateConversionOrigins PCUICSafeConversionComplete.
From Partial Require Util.
Module TemplateConversionTwoContextsProgress.
Arguments existT {A P}.
(** Binder descent for the two-context checker follows the original
    certificates, without normalization after context conversion. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.
Import PCUICContextConversionTyp.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPartialProofs.TemplateConversionPartialTypes TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder TemplateConversionPrincipalReaders.TemplateConversionContextualJoint TemplateConversionOrigins.TemplateConversionOriginProgress TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_partial_shortcut_reflexive t : template_partial_shortcut t t = true.
Proof.
 assert (same : TemplateSyntaxEquality.eqb_template_term t t = true) by
   exact (@ReflectEq.eqb_refl Ast.term template_term_reflect t).
 destruct t; unfold template_partial_shortcut; fold template_partial_shortcut;
   rw same; reflexivity.
Qed.

Lemma template_partial_shortcut_product_components na A B nb D E
 (accepted : template_partial_shortcut (Ast.tProd na A B) (Ast.tProd nb D E) = true) :
 eq_binder_annot na nb /\ template_partial_shortcut A D = true /\
   template_partial_shortcut B E = true.
Proof.
 change ((if TemplateSyntaxEquality.eqb_template_term (Ast.tProd na A B) (Ast.tProd nb D E) then true else
   if (if eqb na.(binder_relevance) nb.(binder_relevance) then template_partial_shortcut A D else false)
   then template_partial_shortcut B E else false) = true) in accepted.
 destruct (TemplateSyntaxEquality.eqb_template_term (Ast.tProd na A B) (Ast.tProd nb D E)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   injection same as -> -> ->. split; [reflexivity|].
   split; apply template_partial_shortcut_reflexive.
 - destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:names; [|discriminate].
   destruct (template_partial_shortcut A D) eqn:domains; [|discriminate].
   split; [exact (ReflectEq.eqb_eq _ _ names)|]. exact (conj eq_refl accepted).
Qed.

(** The split checker on two types answers [true] exactly when the types are
    related by a [Chain] in the left context (TO_REVIEW note 43, option 1):
    the two sides may sit at different sorts and differ by lifts, which
    erasure forgets. Conversion at equal sorts is recovered by
    [template_split_type_agreement_decide]. *)
Definition template_split_type_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (declarations : Ast.Env.global_declarations)
 `{backend : template_split_backend declarations (template_universes Σ)}
 (p : template_type_origin (Σ := Σ)) : Prop :=
 exists answer, graph (@template_split_body declarations (template_universes Σ) backend)
   (split_compare (trans_local p.(types_left).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local p.(types_right).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)))
   (Some answer) /\
 (answer = true <-> ∥ PCUICConversionChain.Chain Σ p.(types_left).(problem_context)
   p.(types_left).(problem_left) p.(types_right).(problem_left) ∥).

Lemma template_split_type_shortcut_chain {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 `{backend : template_split_backend declarations (template_universes Σ)}
 (p : template_type_origin (Σ := Σ))
 (agreement : template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p)
 (shortcut : template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left)) = true) :
 ∥ PCUICConversionChain.Chain Σ p.(types_left).(problem_context) p.(types_left).(problem_left) p.(types_right).(problem_left) ∥.
Proof.
 destruct agreement as [answer [computed verdict]].
 pose proof (accepted := template_backend_compare_shortcut declarations (template_universes Σ)
   (trans_local p.(types_left).(problem_context)) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local p.(types_right).(problem_context)) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)) shortcut).
 pose proof (same := graph_functional (@template_split_body declarations (template_universes Σ) backend)
   _ _ _ computed accepted).
 injection same as ->. now apply verdict.
Qed.

(** At sorts the comparison treats as equal, the chain answer is the
    conversion answer of [template_type_origin_decide]. *)
Lemma template_split_type_agreement_decide {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 `{backend : template_split_backend declarations (template_universes Σ)}
 (p : template_type_origin (Σ := Σ))
 (agreement : template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p)
 (sorts : normal_sort_eqb Σ p.(types_left_sort) p.(types_right_sort) = true) :
 graph (@template_split_body declarations (template_universes Σ) backend)
   (split_compare (trans_local p.(types_left).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local p.(types_right).(problem_context))
     (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)))
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison p))).
Proof.
 destruct agreement as [answer [computed verdict]].
 enough (answer = conversion_answer (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison p))
   as <- by exact computed.
 pose proof (template_type_origin_left p) as [left].
 pose proof (template_type_origin_right_common wfΣ p) as [right].
 destruct (template_type_origin_decide wfΣ hInj hHeads hNorm hComparison p) as [[yes]|error no].
 - apply verdict. exact (sq (PCUICConversionChain.chain_cons (_; yes) (PCUICConversionChain.chain_nil _ _ _))).
 - destruct answer; [|reflexivity]. exfalso. apply no.
   destruct (proj1 verdict eq_refl) as [chain]. apply sq.
   exact (PCUICNormalComparisonInduction.chain_conversion_at_sort wfΣ hNorm hInj hComparison chain left right sorts).
Qed.

Section RetainedProducts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

(** Product requests can carry either value or type certificates, including
    retained reduction prefixes. The component selector handles all of these
    representations, so the shared induction can use this theorem directly.
    The codomains are compared in contexts extended by domains that are only
    chain related, which the context moves of [types_contexts] allow. *)
Theorem template_split_type_products_agreement (parent : template_type_origin (Σ := Σ))
 na sa sb A B nb sc sd D E
 (left_shape : parent.(types_left).(problem_left) = tProd na sa sb A B)
 (right_shape : parent.(types_right).(problem_left) = tProd nb sc sd D E)
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child, template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left_typed].
 pose proof (template_type_origin_right parent) as [right_typed].
 pose proof (template_type_origin_right_common wfΣ parent) as [right_common_product].
 rw left_shape in left_typed. rw right_shape in right_typed, right_common_product.
 unfold template_split_type_agreement. rw left_shape right_shape.
 destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:binders.
 2: {
   assert (shortcut : template_partial_shortcut (trans (tProd na sa sb A B))
     (trans (tProd nb sc sd D E)) = false).
   { destruct (template_partial_shortcut _ _) eqn:checked; [|reflexivity].
     destruct (template_partial_shortcut_product_components _ _ _ _ _ _ checked) as [annots _].
     change (na.(binder_relevance) = nb.(binder_relevance)) in annots.
     rw annots ReflectEq.eqb_refl in binders. discriminate. }
   exists false. split.
   - apply template_backend_compare_products; [exact shortcut|]. rw binders. constructor.
   - split; [discriminate|]. intros [chain].
     destruct (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj left_typed right_common_product chain) as [annots _].
     change (na.(binder_relevance) = nb.(binder_relevance)) in annots.
     rw annots ReflectEq.eqb_refl in binders. discriminate. }
 pose proof (ReflectEq.eqb_eq _ _ binders) as annots.
 pose (domain_request := template_contextual_types wfΣ
   parent.(types_left).(problem_context) parent.(types_right).(problem_context) A D sa sc
   (prod_domain (sq wfΣ) (sq left_typed)) (prod_domain (sq wfΣ) (sq right_typed)) parent.(types_contexts)).
 pose (domain_lower := template_type_product_select wfΣ hInj hHeads hNorm hComparison
   parent domain_request na sa sb A B nb sc sd D E left_shape right_shape supported
   (or_introl eq_refl) (or_introl eq_refl)).
 pose proof (domain_agreement := earlier domain_request domain_lower).
 pose proof domain_agreement as [domain_answer [domain_graph domain_verdict]].
 destruct domain_answer.
 2: {
   assert (shortcut : template_partial_shortcut (trans (tProd na sa sb A B))
     (trans (tProd nb sc sd D E)) = false).
   { destruct (template_partial_shortcut _ _) eqn:checked; [|reflexivity].
     destruct (template_partial_shortcut_product_components _ _ _ _ _ _ checked) as [_ [domain_shortcut _]].
     pose proof (template_split_type_shortcut_chain wfΣ hInj hHeads hNorm hComparison
       declarations domain_request domain_agreement domain_shortcut) as chain.
     discriminate (proj2 domain_verdict chain). }
   exists false. split.
   - apply template_backend_compare_products; [exact shortcut|]. rw binders.
     apply template_backend_and_false, template_backend_compare. exact domain_graph.
   - split; [discriminate|]. intros [chain]. apply (proj2 domain_verdict). apply sq.
     exact (snd (snd (PCUICSafeConversionElChains.chain_products_domains wfΣ hNorm hInj left_typed right_common_product chain))). }
 destruct (proj1 domain_verdict eq_refl) as [domains].
 pose proof (prod_codomain (sq wfΣ) (sq left_typed)) as [codomainL].
 pose proof (prod_codomain (sq wfΣ) (sq right_typed)) as [codomainR].
 pose (body_contexts := match parent.(types_contexts) with sq contexts =>
   sq (PCUICSafeConversionElChains.ctx_moves_vass_chain wfΣ contexts
     (typing_wf_local codomainL) (typing_wf_local codomainR) domains) end).
 pose (body_request := template_contextual_types wfΣ
   (parent.(types_left).(problem_context) ,, vass na sa A)
   (parent.(types_right).(problem_context) ,, vass nb sc D) B E sb sd
   (prod_codomain (sq wfΣ) (sq left_typed)) (prod_codomain (sq wfΣ) (sq right_typed)) body_contexts).
 pose (body_lower := template_type_product_select wfΣ hInj hHeads hNorm hComparison
   parent body_request na sa sb A B nb sc sd D E left_shape right_shape supported
   (or_intror eq_refl) (or_intror eq_refl)).
 pose proof (body_agreement := earlier body_request body_lower).
 pose proof body_agreement as [body_answer [body_graph body_verdict]].
 exists body_answer. split.
 - destruct (template_partial_shortcut (trans (tProd na sa sb A B))
     (trans (tProd nb sc sd D E))) eqn:shortcut.
   + destruct (template_partial_shortcut_product_components _ _ _ _ _ _ shortcut) as [_ [_ body_shortcut]].
     pose proof (template_split_type_shortcut_chain wfΣ hInj hHeads hNorm hComparison
       declarations body_request body_agreement body_shortcut) as chain.
     rw (proj2 body_verdict chain). now apply template_backend_compare_shortcut.
   + apply template_backend_compare_products; [exact shortcut|]. rw binders.
     apply template_backend_and_true.
     * apply template_backend_compare. exact domain_graph.
     * apply template_backend_compare.
       rw -(trans_local_assumption na sa A parent.(types_left).(problem_context))
         -(trans_local_assumption nb sc D parent.(types_right).(problem_context)). exact body_graph.
 - split.
   + intro yes. destruct (proj1 body_verdict yes) as [codomains].
     pose proof (template_type_origin_right_common wfΣ body_request) as [right_codomain].
     apply sq. exact (PCUICSafeConversionElChains.product_chain_lifted wfΣ hNorm hInj hComparison
       left_typed right_common_product annots domains right_codomain codomains).
   + intros [chain]. apply (proj2 body_verdict). apply sq.
     exact (PCUICSafeConversionElChains.chain_products_codomains wfΣ hNorm hInj left_typed chain).
Qed.
End RetainedProducts.

Section Sorts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.

Lemma template_split_sorts_compute Γ Δ x y :
 graph (@template_split_body declarations (template_universes Σ) backend)
   (split_compare Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     Δ (Ast.tSort Sort.type0) (Sort.super Sort.type0) (Ast.tSort x) (Ast.tSort y))
   (Some (normal_sort_eqb Σ x y)).
Proof.
 assert (shortcut : template_partial_shortcut (Ast.tSort x) (Ast.tSort y) = eqb x y).
 { cbn [template_partial_shortcut TemplateSyntaxEquality.eqb_template_term TemplateSyntaxEquality.template_physical_shortcut template_surface_step].
   destruct (eqb x y); reflexivity. }
 destruct (eqb x y) eqn:same.
 - apply ReflectEq.eqb_eq in same. subst y. rw normal_sort_eqb_refl.
   apply template_backend_compare_shortcut. exact shortcut.
 - apply template_backend_compare_sorts. exact shortcut.
Qed.

(** Sort comparison agrees with declarative conversion even when the two
    sorting judgments and their source contexts differ. *)
Theorem template_split_sorts_agreement (p : template_type_origin (Σ := Σ)) x y
 (left_shape : p.(types_left).(problem_left) = tSort x)
 (right_shape : p.(types_right).(problem_left) = tSort y) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations p.
Proof.
 pose proof (template_type_origin_left p) as [left].
 pose proof (template_type_origin_right_common wfΣ p) as [right].
 rw left_shape in left. rw right_shape in right.
 unfold template_split_type_agreement. rw left_shape right_shape.
 exists (normal_sort_eqb Σ x y). split; [apply template_split_sorts_compute|]. split.
 - intro equal. apply normal_sort_eqb_spec in equal. apply sq.
   refine (PCUICConversionChain.chain_cons (_; _) (PCUICConversionChain.chain_nil _ _ _)).
   refine (conv_retarget (wfΣ := wfΣ) (A := tSort (Sort.super y)) _ left).
   apply conv_Sort; [exact (typing_wf_local left)|exact (typing_sort_wf wfΣ left)|
     exact (typing_sort_wf wfΣ right)|exact equal].
 - intros [chain]. apply normal_sort_eqb_spec.
   exact (PCUICChainCollapse.chain_sorts_collapse wfΣ hNorm hInj (typing_wf_local left)
     (typing_sort_wf wfΣ left) chain).
Qed.
End Sorts.

Section SortProduct.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.

Theorem template_split_sort_product_agreement (parent : template_type_origin (Σ := Σ))
 x na sa sb A B (product_left : bool)
 (left_shape : parent.(types_left).(problem_left) =
   if product_left then tProd na sa sb A B else tSort x)
 (right_shape : parent.(types_right).(problem_left) =
   if product_left then tSort x else tProd na sa sb A B) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left_typed].
 pose proof (template_type_origin_right_common wfΣ parent) as [right_typed].
 rw left_shape in left_typed. rw right_shape in right_typed.
 unfold template_split_type_agreement. rw left_shape right_shape.
 exists false. split.
 2: { split; [discriminate|]. intros [chain]. exfalso.
   destruct product_left.
   - pose proof (wf_sort_of := typing_sort_wf wfΣ right_typed).
     exact (TemplateConversionSimulations.TemplateConversionSimulation.chain_sort_product_absurd wfΣ hInj hNorm
       (typing_wf_local left_typed) wf_sort_of (PCUICConversionChain.chain_sym chain)).
   - exact (TemplateConversionSimulations.TemplateConversionSimulation.chain_sort_product_absurd wfΣ hInj hNorm
       (typing_wf_local left_typed) (typing_sort_wf wfΣ left_typed) chain). }
 destruct product_left.
 - exact (template_backend_compare_sort_product declarations (template_universes Σ)
     _ _ x na (trans A) (trans B) true).
 - exact (template_backend_compare_sort_product declarations (template_universes Σ)
     _ _ x na (trans A) (trans B) false).
Qed.
End SortProduct.

(** These exposed type families are discharged by the shared induction. *)
Definition template_split_type_heads (t u : term) : bool :=
 match t, u with
 | tSort _, tSort _ | tProd _ _ _ _ _, tProd _ _ _ _ _
 | tSort _, tProd _ _ _ _ _ | tProd _ _ _ _ _, tSort _ => true
 | _, _ => false
 end.

Theorem template_split_type_heads_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) declarations
 `{backend : template_split_backend declarations (template_universes Σ)}
 (parent : template_type_origin (Σ := Σ))
 (heads : template_split_type_heads parent.(types_left).(problem_left)
   parent.(types_right).(problem_left) = true)
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child, template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations child) :
 template_split_type_agreement wfΣ hInj hHeads hNorm hComparison declarations parent.
Proof.
 unfold template_split_type_heads in heads.
 destruct parent.(types_left).(problem_left) eqn:left_shape; try discriminate heads;
   destruct parent.(types_right).(problem_left) eqn:right_shape; try discriminate heads.
 - eapply template_split_sorts_agreement; eassumption.
 - eapply (template_split_sort_product_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ false); eassumption.
 - eapply (template_split_sort_product_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ true); eassumption.
 - eapply template_split_type_products_agreement; eassumption.
Qed.
End TemplateConversionTwoContextsProgress.

(** * [TemplateConversionTwoContextsGlobalHeads] *)
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal.
From MetaRocq.SafeChecker Require TemplateConversionAgreements.
From MetaRocq.SafeChecker Require TemplateConversionSimulations.
Module TemplateConversionTwoContextsGlobalHeads.
Arguments existT {A P}.
(** Agreement of bare inductive and constructor heads, including the
    structural shortcut and negative universe or declaration comparisons. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICDeepNormal PCUICNormalSound.

Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations.TemplateConversionSyntactic TemplateSyntaxEquality TemplateConversionSimulations.TemplateConversionReadiness TemplateConversionAgreements.TemplateConversionPositive TemplateConversionSimulations.TemplateConversionSpine TemplateConversionFoundations.TemplateConversionCase TemplateConversionAgreements.TemplateConversionGlobalPositive TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsProgress PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_split_global_shortcut_same h g
 (left : template_global_head h = true) (right : template_global_head g = true)
 (accepted : template_partial_shortcut h g = true) : h = g.
Proof.
 destruct h; try discriminate left; destruct g; try discriminate right.
 all: unfold template_partial_shortcut in accepted.
 all: match type of accepted with context [TemplateSyntaxEquality.eqb_template_term ?x ?y] =>
   destruct (TemplateSyntaxEquality.eqb_template_term x y) eqn:same end.
 all: try solve [exact (@ReflectEq.eqb_eq Ast.term template_term_reflect _ _ same)].
 all: cbn [template_surface_step] in accepted; try discriminate.
 all: repeat match type of accepted with
   | context [if ?test then _ else _] => destruct test eqn:?; try discriminate
   end.
 all: repeat match goal with H : (if ?test then _ else _) = true |- _ =>
   destruct test eqn:?; try discriminate end.
 all: repeat match goal with H : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in H end.
 all: subst; reflexivity.
Qed.

Lemma template_split_shortcut_list xs ys :
 lazy_forallb2 template_partial_shortcut xs ys = true ->
 All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 induction xs as [|x xs ih] in ys |- *; destruct ys as [|y ys]; cbn; try discriminate.
 - intro accepted. constructor.
 - destruct (template_partial_shortcut x y) eqn:head; [|discriminate].
   intro tail. constructor; [exact head|exact (ih _ tail)].
Qed.

Lemma template_split_global_app_shortcut h g xs ys
 (left : template_global_head h = true) (right : template_global_head g = true)
 (accepted : template_partial_shortcut (Ast.tApp h xs) (Ast.tApp g ys) = true) :
 (h = g) * All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 assert (surfaceL : template_surface_step (Ast.tApp h xs) = None).
 { destruct h; try discriminate left; reflexivity. }
 assert (surfaceR : template_surface_step (Ast.tApp g ys) = None).
 { destruct g; try discriminate right; reflexivity. }
 unfold template_partial_shortcut at 1 in accepted. fold template_partial_shortcut in accepted.
 rw surfaceL surfaceR in accepted.
 destruct (TemplateSyntaxEquality.eqb_template_term (Ast.tApp h xs) (Ast.tApp g ys)) eqn:identical.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
   injection identical as -> ->. split; [reflexivity|].
   clear surfaceL surfaceR accepted. induction ys as [|y ys ih]; [constructor|].
   constructor; [apply template_partial_shortcut_reflexive|exact ih].
 - destruct (template_partial_shortcut h g) eqn:heads; [|discriminate accepted].
   split.
   + exact (template_split_global_shortcut_same h g left right heads).
   + apply template_split_shortcut_list. exact accepted.
Qed.

Lemma template_split_global_spine_shortcut h g xs ys
 (left : template_global_head h = true) (right : template_global_head g = true)
 (accepted : template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys) = true) :
 (h = g) * All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 destruct xs as [|x xs], ys as [|y ys].
 - split; [exact (template_split_global_shortcut_same h g left right accepted)|constructor].
 - destruct h, g; try discriminate left; try discriminate right; discriminate accepted.
 - destruct h, g; try discriminate left; try discriminate right; discriminate accepted.
 - assert (left_app : Ast.mkApps h (x :: xs) = Ast.tApp h (x :: xs)).
   { destruct h; try discriminate left; reflexivity. }
   assert (right_app : Ast.mkApps g (y :: ys) = Ast.tApp g (y :: ys)).
   { destruct g; try discriminate right; reflexivity. }
   rw left_app right_app in accepted.
   exact (template_split_global_app_shortcut h g _ _ left right accepted).
Qed.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Theorem template_split_global_head_agreement Γ Δ h g
 (left : template_global_head h = true) (right : template_global_head g = true) :
 exists answer, graph body (split_neutral Γ Δ h g) (Some answer) /\
   (answer = true <-> template_global_head_agree Σ h g).
Proof.
 destruct (template_partial_shortcut h g) eqn:shortcut.
 - exists true. split; [apply template_split_neutral_shortcut; exact shortcut|].
   split; [intro accepted|reflexivity].
   pose proof (template_split_global_shortcut_same h g left right shortcut) as ->.
   apply template_global_head_agree_refl. exact right.
 - destruct h; try discriminate left; destruct g; try discriminate right.
   + destruct (eqb ind ind0) eqn:family.
     * destruct (template_masked_compare_some (Σ := Σ) ind u u0) as [masked computed].
       exists masked. split.
       -- apply orec_returns_graph; try template_split_unfold backend.
          try template_split_unfold backend;
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tInd ind u) (Ast.tInd ind0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut family.
          fold universes. change (template_universes Σ) with universes in computed. rw computed. constructor.
       -- cbn [template_global_head_agree].
          apply ReflectEq.eqb_eq in family. subst ind0.
          rw computed. split; [intros ->; split; reflexivity|].
          intros [_ same]. now injection same.
     * exists false. split.
       -- apply orec_returns_graph; try template_split_unfold backend.
          try template_split_unfold backend;
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tInd ind u) (Ast.tInd ind0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut family. constructor.
       -- split; [discriminate|]. intros [same _]. subst ind0.
          rw ReflectEq.eqb_refl in family. discriminate.
   + exists false. split.
     * apply orec_returns_graph; try template_split_unfold backend.
       try template_split_unfold backend;
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
         (TemplateSplit.neutral_step declarations universes Γ Δ
           (Ast.tInd ind u) (Ast.tConstruct ind0 idx u0)) answer) end.
       unfold TemplateSplit.neutral_step. rw shortcut. constructor.
     * split; [discriminate|contradiction].
   + exists false. split.
     * apply orec_returns_graph; try template_split_unfold backend.
       try template_split_unfold backend;
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
         (TemplateSplit.neutral_step declarations universes Γ Δ
           (Ast.tConstruct ind idx u) (Ast.tInd ind0 u0)) answer) end.
       unfold TemplateSplit.neutral_step. rw shortcut. constructor.
     * split; [discriminate|contradiction].
   + destruct (eqb ind ind0 && Nat.eqb idx idx0) eqn:metadata.
     * destruct (template_masked_compare_some (Σ := Σ) ind u u0) as [masked computed].
       exists masked. split.
       -- apply orec_returns_graph; try template_split_unfold backend.
          try template_split_unfold backend;
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tConstruct ind idx u) (Ast.tConstruct ind0 idx0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut metadata.
          fold universes. change (template_universes Σ) with universes in computed. rw computed. constructor.
       -- cbn [template_global_head_agree].
          apply andb_true_iff in metadata as [family index].
          apply ReflectEq.eqb_eq in family. apply Nat.eqb_eq in index. subst ind0 idx0.
          rw computed. split; [intros ->; repeat split; reflexivity|].
          intros [_ [_ same]]. now injection same.
     * exists false. split.
       -- apply orec_returns_graph; try template_split_unfold backend.
          try template_split_unfold backend;
          match goal with |- orec_returns _ _ ?answer => change (orec_returns body
            (TemplateSplit.neutral_step declarations universes Γ Δ
              (Ast.tConstruct ind idx u) (Ast.tConstruct ind0 idx0 u0)) answer) end.
          unfold TemplateSplit.neutral_step. rw shortcut metadata. constructor.
       -- split; [discriminate|]. intros [family [index _]]. subst ind0 idx0.
          rw ReflectEq.eqb_refl Nat.eqb_refl in metadata. discriminate.
Qed.

(** Compose the head verdict with the dependent argument walk. The shortcut
    certificate is supplied by that same walk's smaller comparisons. *)
Theorem template_split_global_node_agreement Γ Δ h g xs ys (arguments_related : Prop)
 (left : template_global_head h = true) (right : template_global_head g = true)
 (components : template_global_head_agree Σ h g ->
   exists A B answer,
     graph body (split_local (request_infer Γ h)) (Some A) /\
     graph body (split_local (request_infer Δ g)) (Some B) /\
     orec_returns body (TemplateSplit.arguments Γ Δ A B xs ys) (Some answer) /\
     (answer = true <-> arguments_related) /\
     (All2 (fun a b => template_partial_shortcut a b = true) xs ys -> answer = true)) :
 exists answer, graph body (split_neutral Γ Δ (Ast.mkApps h xs) (Ast.mkApps g ys)) (Some answer) /\
   (answer = true <-> template_global_head_agree Σ h g /\ arguments_related).
Proof.
 destruct (template_split_global_head_agreement Γ Δ h g left right) as [head_answer [heads head_correct]].
 destruct head_answer.
 - pose proof (agree := proj1 head_correct eq_refl).
   destruct (components agree) as [A [B [answer [inferredL [inferredR [compared [correct shortcuts]]]]]]].
   exists answer. split.
   + destruct (template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys)) eqn:shortcut.
     * destruct (template_split_global_spine_shortcut h g xs ys left right shortcut) as [same paired].
       pose proof (shortcuts paired) as ->. apply template_split_neutral_shortcut. exact shortcut.
     * destruct xs as [|x xs], ys as [|y ys].
       -- apply orec_returns_ret_inv in compared. injection compared as <-. exact heads.
       -- apply orec_returns_ret_inv in compared. injection compared as <-.
          destruct h, g; try discriminate left; try discriminate right;
            apply orec_returns_graph; try template_split_unfold backend; constructor.
       -- apply orec_returns_ret_inv in compared. injection compared as <-.
          destruct h, g; try discriminate left; try discriminate right;
            apply orec_returns_graph; try template_split_unfold backend; constructor.
       -- assert (appL : Ast.mkApps h (x :: xs) = Ast.tApp h (x :: xs)).
          { destruct h; try discriminate left; reflexivity. }
          assert (appR : Ast.mkApps g (y :: ys) = Ast.tApp g (y :: ys)).
          { destruct g; try discriminate right; reflexivity. }
          rw appL appR in shortcut |- *.
          eapply template_backend_application; eassumption.
   + split.
     * intro accepted. exact (conj agree (proj1 correct accepted)).
     * intros [_ converted]. exact (proj2 correct converted).
 - assert (shortcut : template_partial_shortcut (Ast.mkApps h xs) (Ast.mkApps g ys) = false).
   { destruct (template_partial_shortcut _ _) eqn:checked; [|reflexivity].
     destruct (template_split_global_spine_shortcut h g xs ys left right checked) as [same paired].
     subst g. pose proof (proj2 head_correct (template_global_head_agree_refl h left)).
     discriminate. }
   exists false. split.
   + destruct xs as [|x xs], ys as [|y ys].
     * exact heads.
     * destruct h, g; try discriminate left; try discriminate right;
         apply orec_returns_graph; try template_split_unfold backend; constructor.
     * destruct h, g; try discriminate left; try discriminate right;
         apply orec_returns_graph; try template_split_unfold backend; constructor.
     * assert (appL : Ast.mkApps h (x :: xs) = Ast.tApp h (x :: xs)).
       { destruct h; try discriminate left; reflexivity. }
       assert (appR : Ast.mkApps g (y :: ys) = Ast.tApp g (y :: ys)).
       { destruct g; try discriminate right; reflexivity. }
       rw appL appR in shortcut |- *.
       apply orec_returns_graph; try template_split_unfold backend.
       try template_split_unfold backend.
 change (orec_returns body (TemplateSplit.neutral_step declarations universes Γ Δ
         (Ast.tApp h (x :: xs)) (Ast.tApp g (y :: ys))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut.
       apply template_backend_and_false, template_backend_neutral. exact heads.
   + split; [discriminate|]. intros [agree _]. exact (proj2 head_correct agree).
Qed.
End Agreement.
End TemplateConversionTwoContextsGlobalHeads.

(** * [TemplateConversionPartialSoundness] *)
From MetaRocq.Common Require Reflect.
From MetaRocq.PCUIC Require PCUICAstUtils PCUICInduction PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
From MetaRocq.SafeChecker Require TemplateCheckCompleteness.
Module TemplateConversionPartialSoundness.
Arguments existT {A P}.
(** Soundness of every successful total shortcut on well-typed erasures. *)
Import utils.
Import config BasicAst Universes Reflect.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionShortcutSoundness TemplateConversionShortcutStructure TemplateConversionVerdicts.TemplateConversionErasureCoherence TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateConversionSimulations.TemplateConversionBinders TemplateConversionSimulations.TemplateConversionReduction TemplateSyntaxEquality TemplateCheckCompleteness TemplateConversionTwoContextsGlobalHeads TemplateConversionSimulations.TemplateConversionJoin.
Import Equations.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_partial_product_global reverse Γ f na sa sb A B g
 (typed : Σ ⨾ Γ ⊢ f : tProd na sa sb A B) (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_shortcut g (trans f)
   else template_partial_shortcut (trans f) g) = true) : False.
Proof.
 destruct (template_partial_global_origin reverse (trans f) g global accepted)
   as [immediate|[reduced [step exposed]]].
 - rw (template_product_head_not_raw_global wfΣ hInj hNorm typed) in immediate. discriminate.
 - destruct (template_surface_step_sound wfΣ hInj hNorm typed step) as [v [erased converted]].
   rw -erased in exposed.
   rw (template_product_head_not_raw_global wfΣ hInj hNorm
     (conv_typing wfΣ _  _ _ _ converted).2) in exposed. discriminate.
Qed.

(** A function applied to a nonempty Template spine never matches a
    saturated global node. The function may be an application or an arity
    lift, both of which [trans] flattens into the spine. *)
Lemma template_partial_function_global reverse f : forall Γ na sa sb A B g ys l
 (typed : Σ ⨾ Γ ⊢ f : tProd na sa sb A B) (nonempty : l <> [])
 (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_structure (Ast.mkApps g ys) (Ast.mkApps (trans f) l)
   else template_partial_structure (Ast.mkApps (trans f) l) (Ast.mkApps g ys)) = true), False.
Proof.
 assert (atom : forall f, isApp f = false ->
   match f with tUpA _ _ _ => False | _ => True end ->
   forall Γ na sa sb A B g ys l
   (typed : typing Σ Γ f (tProd na sa sb A B)) (nonempty : l <> [])
   (global : template_global_head g = true)
   (accepted : (if reverse then template_partial_structure (Ast.mkApps g ys) (Ast.mkApps (trans f) l)
     else template_partial_structure (Ast.mkApps (trans f) l) (Ast.mkApps g ys)) = true), False).
 { clear f. intros f not_app plain Γ na sa sb A B g ys l typed nonempty global accepted.
   pose proof (no_prefix := template_product_head_no_prefix wfΣ hInj hNorm typed plain).
   assert (raw_not_app : Ast.isApp (trans f) = false).
   { rw (template_origin_trans f not_app) no_prefix /=.
     exact (template_origin_head_not_app f not_app). }
   rw (template_nonempty_mkApps (trans f) l raw_not_app nonempty) in accepted.
   assert (global_not_app : Ast.isApp g = false).
   { destruct g; try discriminate global; reflexivity. }
   destruct ys as [|y ys].
   { destruct reverse; destruct g; try discriminate global; discriminate accepted. }
   rw (template_nonempty_mkApps g (y :: ys) global_not_app ltac:(discriminate)) in accepted.
   assert (heads : (if reverse then template_partial_shortcut g (trans f)
     else template_partial_shortcut (trans f) g) = true).
   { destruct reverse; exact (@product_proof _ _
       (template_partial_structure_application _ _ _ _ accepted)). }
   exact (template_partial_product_global reverse Γ f _ _ _ _ _ g typed global heads). }
 induction f; intros Γ na0 sa0 sb0 A0 B0 g ys spine typed nonempty global accepted.
 all: try solve [refine (atom _ _ _ _ _ _ _ _ _ _ _ _ typed nonempty global accepted);
   [reflexivity|exact I]].
 - cbn [trans] in accepted. rw AstUtils.mkApps_app in accepted.
   refine (IHf3 _ _ _ _ _ _ g ys _ (annotated_app_head typed) _ global accepted).
   cbn [app]. discriminate.
 - destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
     as (? & ? & ? & ? & ? & ? & ? & ? & -> & hf & _).
   exact (IHf2 _ _ _ _ _ _ g ys spine hf nonempty global accepted).
Qed.

Lemma template_partial_application_global reverse Γ f args T g ys
 (not_app : isApp f = false) (nonempty : args <> [])
 (typed : Σ ⨾ Γ ⊢ mkApps f args : T) (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_structure (Ast.mkApps g ys) (trans (mkApps f args))
   else template_partial_structure (trans (mkApps f args)) (Ast.mkApps g ys)) = true) : False.
Proof.
 rw trans_mkApps in accepted.
 destruct args as [|a args]; [contradiction|].
 change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
 destruct (template_mkApps_components_typed typed) as [[F head] tail].
 refine (template_partial_function_global reverse f _ _ _ _ _ _ g ys _
   (annotated_app_head head) _ global accepted).
 cbn [map]. discriminate.
Qed.

Lemma template_partial_source_application_global reverse Γ t T g ys
 (app : isApp t = true) (typed : Σ ⨾ Γ ⊢ t : T) (global : template_global_head g = true)
 (accepted : (if reverse then template_partial_structure (Ast.mkApps g ys) (trans t)
   else template_partial_structure (trans t) (Ast.mkApps g ys)) = true) : False.
Proof.
 destruct (decompose_app t) as [f args] eqn:decomposed.
 pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
 pose proof (rebuilt := decompose_app_inv decomposed).
 assert (nonempty : args <> []).
 { intro empty. rw rebuilt empty /= in app. rw app in not_app. discriminate. }
 rw rebuilt in typed, accepted.
 exact (template_partial_application_global reverse Γ f args T g ys not_app nonempty typed global accepted).
Qed.


(** Lifts are erased by [trans], so a shortcut sees through them; a join
    carries over to a lifted side by the congruence of lifts. *)
Lemma join_up_right {Γ Γ' t u s s'} :
 template_erased_join Σ Γ Γ' t u -> template_erased_join Σ Γ Γ' t (tUp s s' u).
Proof.
 intros join A B left right.
 destruct (PCUICConversionBoundary.inversion_tUp right) as [inner [ws' l]].
 destruct (join _ _ left inner) as [[t' [u' [ct [cu e]]]]].
 apply sq. exists t', (tUp s s' u'). split; [exact ct|split; [|exact e]].
 eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact right].
 eapply conv_Up. all: first [exact (PCUICWfUniverses.typing_wf_sort wfΣ inner)|exact ws'|exact l|exact cu
   |exact (Universes.eq_sort_refl _)|idtac].
Qed.

Lemma join_up_left {Γ Γ' t u s s'} :
 template_erased_join Σ Γ Γ' t u -> template_erased_join Σ Γ Γ' (tUp s s' t) u.
Proof.
 intros join A B left right.
 destruct (PCUICConversionBoundary.inversion_tUp left) as [inner [ws' l]].
 destruct (join _ _ inner right) as [[t' [u' [ct [cu e]]]]].
 apply sq. exists (tUp s s' t'), u'. split; [|split; [exact cu|exact e]].
 eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact left].
 eapply conv_Up. all: first [exact (PCUICWfUniverses.typing_wf_sort wfΣ inner)|exact ws'|exact l|exact ct
   |exact (Universes.eq_sort_refl _)|idtac].
Qed.

(** A literal is convertible with its expansion, so a join of the
    expansions is a join of the literals. *)
Lemma join_str_left {Γ Γ' t u n p} :
 template_erased_join Σ Γ Γ' t u -> template_erased_join Σ Γ Γ' (tStr n p t) u.
Proof.
 intros join A B left right.
 pose proof (c := PCUICAlphaAdmissible.string_literal_conversion (wfΣ := wfΣ) left).
 pose proof (he := (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ c).2).
 destruct (join _ _ he right) as [[t' [u' [ct [cu e]]]]].
 apply sq. exists t', u'. split; [|split; [exact cu|exact e]].
 eapply conv_Trans; [exact (PCUICClosedTyp.wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local left))|exact c|exact ct].
Qed.

Lemma join_str_right {Γ Γ' t u n p} :
 template_erased_join Σ Γ Γ' t u -> template_erased_join Σ Γ Γ' t (tStr n p u).
Proof.
 intros join A B left right.
 pose proof (c := PCUICAlphaAdmissible.string_literal_conversion (wfΣ := wfΣ) right).
 pose proof (hu := (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ c).2).
 destruct (join _ _ left hu) as [[t' [u' [ct [cu e]]]]].
 apply sq. exists t', u'. split; [exact ct|split; [|exact e]].
 eapply conv_Trans; [exact (PCUICClosedTyp.wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local right))|exact c|exact cu].
Qed.

(** An arity lift is erased like a lift: a join carries over to a lifted
    function by the congruence of arity lifts, at the stored arity. *)
Lemma join_upA_congruence {Γ T s' f f' A}
 (typed : Σ ⨾ Γ ⊢ tUpA T s' f : A)
 (conv : forall X, Σ ⨾ Γ ⊢ f : X -> Σ ⨾ Γ ⊢ f ≡ f' : X) :
 Σ ⨾ Γ ⊢ tUpA T s' f ≡ tUpA T s' f' : A.
Proof.
 destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts typed)
   as (na & sA & sB & D & B & s & sT & sU & -> & hf & hT & hc & ws' & l & hU).
 pose proof (cf' := conv _ hf).
 pose proof (hf' := (PCUICAnnotatedCumulTyping.conv_typing wfΣ _ _ _ _ cf').2).
 eapply PCUICNormalSound.conversion_retype; [exact wfΣ| |exact typed].
 eapply (conv_UpA typing Σ Γ _ _ s' s' f f' sT).
 - exact (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf hT hc (PCUICTyping.typing_tUpA_relevant typed) ws' l hU).
 - exact (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hf' hT hc (PCUICTyping.typing_tUpA_relevant typed) ws' l hU).
 - exact (conv_Refl typing Σ Γ _ _ hT).
 - exact (Universes.compare_sort_refl _ Conv _).
 - exact cf'.
Qed.

Lemma join_upA_right {Γ Γ' t u T s'} :
 template_erased_join Σ Γ Γ' t u -> template_erased_join Σ Γ Γ' t (tUpA T s' u).
Proof.
 intros join A B left right.
 destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts right)
   as (? & ? & ? & ? & ? & ? & ? & ? & -> & inner & _).
 destruct (join _ _ left inner) as [[t' [u' [ct [cu e]]]]].
 apply sq.
 match type of right with typing _ _ (tUpA ?P _ _) _ => exists t', (tUpA P s' u') end.
 split; [exact ct|split; [|exact e]].
 apply (join_upA_congruence right). intros X h.
 exact (PCUICNormalSound.conversion_retype wfΣ cu h).
Qed.

Lemma join_upA_left {Γ Γ' t u T s'} :
 template_erased_join Σ Γ Γ' t u -> template_erased_join Σ Γ Γ' (tUpA T s' t) u.
Proof.
 intros join A B left right.
 destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts left)
   as (? & ? & ? & ? & ? & ? & ? & ? & -> & inner & _).
 destruct (join _ _ inner right) as [[t' [u' [ct [cu e]]]]].
 apply sq.
 match type of left with typing _ _ (tUpA ?P _ _) _ => exists (tUpA P s' t'), u' end.
 split; [|split; [exact cu|exact e]].
 apply (join_upA_congruence left). intros X h.
 exact (PCUICNormalSound.conversion_retype wfΣ ct h).
Qed.

Lemma trans_strip_up u : trans (strip_up u) = trans u.
Proof. induction u; try reflexivity. exact IHu. Qed.

Lemma strip_up_unlifted u : forall s s' A, strip_up u <> tUp s s' A.
Proof. induction u; try discriminate. exact IHu. Qed.

Lemma join_strip_up_right {Γ Γ' t} u :
 template_erased_join Σ Γ Γ' t (strip_up u) -> template_erased_join Σ Γ Γ' t u.
Proof. induction u; try exact id. intro j. exact (join_up_right (IHu j)). Qed.

(** Both kinds of lift are erased by [trans]; a shortcut reads the right
    side through all of them. *)
Fixpoint strip_lifts (t : term) : term :=
  match t with
  | tUp _ _ A => strip_lifts A
  | tUpA _ _ f => strip_lifts f
  | _ => t
  end.

Lemma trans_strip_lifts u : trans (strip_lifts u) = trans u.
Proof. induction u; try reflexivity; assumption. Qed.

Lemma strip_lifts_unlifted u :
 match strip_lifts u with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.
Proof. induction u; try exact I; assumption. Qed.

Lemma join_strip_lifts_right {Γ Γ' t} u :
 template_erased_join Σ Γ Γ' t (strip_lifts u) -> template_erased_join Σ Γ Γ' t u.
Proof.
 induction u; try exact id; intro j.
 - exact (join_up_right (IHu j)).
 - exact (join_upA_right (IHu2 j)).
Qed.

Lemma template_partial_list_sound xs ys Γ Γ'
 (ih : All (fun t => forall u Γ Γ', template_partial_shortcut (trans t) (trans u) = true ->
   template_erased_join Σ Γ Γ' t u) xs)
 (compared : All2 (fun x y => template_partial_shortcut x y = true) (map trans xs) (map trans ys)) :
 All2 (template_erased_join Σ Γ Γ') xs ys.
Proof.
 apply All2_map_inv in compared.
 eapply All2_impl; [exact (All2_All_mix_left ih compared)|].
 intros x y [smaller accepted]. exact (smaller _ _ _ accepted).
Qed.

(** An accepted shortcut joins its two sides, each in its own context: the
    recursive comparisons relate subterms whose types need not be related
    (TO_REVIEW note 39).  Matches and recursive blocks are accepted only by
    the probe (TO_REVIEW note 40). *)
Theorem template_partial_shortcut_sound t :
 forall u Γ Γ', template_partial_shortcut (trans t) (trans u) = true ->
 template_erased_join Σ Γ Γ' t u.
Proof.
 induction t using term_forall_list_ind; intros other Γ Γ' accepted.
 all: try (match goal with
   | IH : forall u Γ Γ', _ -> template_erased_join _ _ _ ?x u
     |- template_erased_join _ _ _ (tUp _ _ ?x) _ =>
       apply join_up_left; exact (IH _ _ _ accepted) end).
 all: try (match goal with
   | IH : forall u Γ Γ', _ -> template_erased_join _ _ _ ?x u
     |- template_erased_join _ _ _ (tUpA _ _ ?x) _ =>
       apply join_upA_left; exact (IH _ _ _ accepted) end).
 all: apply join_strip_lifts_right; rw -(trans_strip_lifts other) in accepted;
 pose proof (unlifted_other := strip_lifts_unlifted other);
 revert accepted unlifted_other; generalize (strip_lifts other); clear other;
 intros other accepted unlifted_other.
 all: lazymatch type of accepted with template_partial_shortcut ?x ?y = true =>
 destruct (template_partial_probe x y) eqn:probe end.
 all: try solve [eapply template_partial_probe_sound; eassumption].
 all: intros T U left right.
 all: pose proof (structural := template_partial_shortcut_structural _ _ probe accepted);
 pose proof (tags := template_partial_structure_tag _ _ structural);
 pose proof (supportedL := template_source_supported left);
 pose proof (supportedR := template_source_supported right);
 destruct other; try contradiction.
 all: try solve [exfalso; exact unlifted_other].
 all: try (match goal with |- ∥ ∑ _ _, convSpec0 _ _ _  (tPrim ?q) _ _ × _ ∥ => destruct q as [? []] end).
 all: try (match goal with |- ∥ ∑ _ _, _ × convSpec0 _ _ _  (tPrim ?q) _ _ × _ ∥ => destruct q as [? []] end).
 all: cbn [trans trans_prim] in tags;
 try rw (template_nonempty_mkApps_tag _ [_] ltac:(discriminate)) in tags;
 cbn [template_syntactic_tag] in tags; try discriminate tags.
 all: try solve [repeat match type of tags with
   | context [map trans ?args] => destruct args; cbn [Ast.mkApps map template_syntactic_tag] in tags
   end; discriminate tags].
 all: try solve [lazymatch type of accepted with
   | template_partial_shortcut (trans ?x) (trans ?y) = true =>
      destruct (template_split_global_spine_shortcut (template_origin_head x) (template_origin_head y)
        (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
        eq_refl eq_refl accepted) as [impossible _]; discriminate impossible
   end].
 all: try solve [cbn [trans template_partial_structure] in structural; discriminate structural].
 - cbn [trans template_partial_structure] in structural.
   apply ReflectEq.eqb_eq in structural. subst n0. exact (join_refl _ _ left right).
 - cbn [trans template_partial_structure] in structural.
   apply ReflectEq.eqb_eq in structural. subst u. exact (join_refl _ _ left right).
 - change (eqb n.(binder_relevance) na.(binder_relevance) &&
     template_partial_shortcut (trans t1) (trans other1) &&
     template_partial_shortcut (trans t2) (trans other2) = true) in structural.
   apply andb_true_iff in structural as [prefix bodies].
   apply andb_true_iff in prefix as [names domains]. apply ReflectEq.eqb_eq in names.
   exact (join_product wfΣ names (IHt1 _ _ _ domains) (IHt2 _ _ _ bodies) _ _ left right).
 - change (eqb n.(binder_relevance) na.(binder_relevance) &&
     template_partial_shortcut (trans t1) (trans other1) &&
     template_partial_shortcut (trans t3) (trans other3) = true) in structural.
   apply andb_true_iff in structural as [prefix bodies].
   apply andb_true_iff in prefix as [names domains]. apply ReflectEq.eqb_eq in names.
   exact (join_lambda wfΣ names (IHt1 _ _ _ domains) (IHt3 _ _ _ bodies) _ _ left right).
 - change (eqb n.(binder_relevance) na.(binder_relevance) &&
     template_partial_shortcut (trans t1) (trans other1) &&
     template_partial_shortcut (trans t2) (trans other2) &&
     template_partial_shortcut (trans t3) (trans other3) = true) in structural.
   apply andb_true_iff in structural as [prefix bodies].
   apply andb_true_iff in prefix as [prefix domains].
   apply andb_true_iff in prefix as [names values]. apply ReflectEq.eqb_eq in names.
   exact (join_letin wfΣ names (IHt1 _ _ _ values) (IHt2 _ _ _ domains) (IHt3 _ _ _ bodies)
     _ _ left right).
 - destruct (template_partial_structure_last _ _ _ _
     (template_flat_trans t3) (template_flat_trans other3) structural) as [functions arguments].
   exact (join_application wfΣ (IHt3 _ _ _ functions) (IHt4 _ _ _ arguments) _ _ left right).
 - exfalso. exact (template_partial_source_application_global false Γ
     (tApp n sA sB t1 t2 t3 t4) T (Ast.tInd ind ui) (map trans args) eq_refl left eq_refl structural).
 - exfalso. exact (template_partial_source_application_global false Γ
     (tApp n sA sB t1 t2 t3 t4) T (Ast.tConstruct ind n0 ui) (map trans args) eq_refl left eq_refl structural).
 - change (eqb s k && eqb u ui = true) in structural.
   apply andb_true_iff in structural as [names instances].
   apply ReflectEq.eqb_eq in names. apply ReflectEq.eqb_eq in instances.
   subst k ui. exact (join_refl _ _ left right).
 - exfalso. exact (template_partial_source_application_global true Γ'
     (tApp na sA sB other1 other2 other3 other4) U (Ast.tInd i u) (map trans args) eq_refl right eq_refl structural).
 - destruct (template_split_global_spine_shortcut (Ast.tInd i u) (Ast.tInd ind ui)
     (map trans args) (map trans args0) eq_refl eq_refl accepted) as [heads arguments].
   injection heads as inds instances. subst ind ui.
   exact (join_inductive wfΣ (template_partial_list_sound _ _ Γ Γ' X arguments) _ _ left right).
 - exfalso. exact (template_partial_source_application_global true Γ'
     (tApp na sA sB other1 other2 other3 other4) U (Ast.tConstruct i n u) (map trans args) eq_refl right eq_refl structural).
 - destruct (template_split_global_spine_shortcut (Ast.tConstruct i n u) (Ast.tConstruct ind n0 ui)
     (map trans args) (map trans args0) eq_refl eq_refl accepted) as [heads arguments].
   injection heads as inds indices instances. subst ind n0 ui.
   exact (join_constructor wfΣ (template_partial_list_sound _ _ Γ Γ' X arguments) _ _ left right).
 - change (eqb s p && template_partial_shortcut (trans t) (trans other) = true) in structural.
   apply andb_true_iff in structural as [projections scrutinees].
   apply ReflectEq.eqb_eq in projections. subst p.
   exact (join_projection wfΣ (IHt _ _ _ scrutinees) _ _ left right).
 - cbn in structural. apply ReflectEq.eqb_eq in structural. subst. exact (join_refl _ _ left right).
 - cbn in structural. apply ReflectEq.eqb_eq in structural. subst. exact (join_refl _ _ left right).
 - cbn in structural. apply ReflectEq.eqb_eq in structural. subst. exact (join_refl _ _ left right).
 - match goal with ih : tPrimProp _ _ |- _ => cbn in ih; destruct ih as (ihT & ihD & ihV) end.
   match goal with |- ∥ ∑ _ _, convSpec0 _ _ _  (tPrim (_; primArrayModel ?x)) _ _ × convSpec0 _ _ _  (tPrim (_; primArrayModel ?y)) _ _ × _ ∥ =>
     change (eqb x.(array_universe) y.(array_universe) &&
       lazy_forallb2 template_partial_shortcut (map trans x.(array_value)) (map trans y.(array_value)) &&
       template_partial_shortcut (trans x.(array_default)) (trans y.(array_default)) &&
       template_partial_shortcut (trans x.(array_type)) (trans y.(array_type)) = true) in structural end.
   repeat rw andb_true_iff in structural.
   destruct structural as [[[eU vals] defaults] types]. apply ReflectEq.eqb_eq in eU.
   refine (join_array wfΣ eU (ihT _ _ _ types) (ihD _ _ _ defaults) _ _ _ left right).
   rw lazy_forallb2_forallb2 in vals.
   eapply All2_impl; [exact (All2_All_mix_left ihV (All2_map_inv (forallb2_All2 vals)))|].
   intros v w [ih [checked]]. exact (ih _ _ _ checked).
 - (* string literals: same names and payload, joined expansions *)
   cbn [trans template_partial_structure] in structural.
   repeat rw andb_true_iff in structural.
   destruct structural as [[_ _] expansions].
   exact (join_str_left (join_str_right (IHt _ _ _ expansions)) _ _ left right).
Qed.
End Soundness.
End TemplateConversionPartialSoundness.

(** * [TemplateConversionTwoContextsReader] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICClosedTyp PCUICCases PCUICGlobalEnv PCUICSize PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks.
Module TemplateConversionTwoContextsReader.
Arguments existT {A P}.
(** Primitive inference graph rules. Projection inference uses the actual
    scrutinee instance and parameters rather than the stored annotations. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICGlobalEnv PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialInference TemplateConversionPartialProofs.TemplateConversionPartialSimulation PartialFixpoint TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress TemplateConversionPrincipalReaders.TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalSources TemplateConversionPrincipalReaders.TemplateConversionCertifiedReader TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Immediate.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Lemma template_split_immediate_inference Γ t A
 (immediate : template_partial_immediate_reader t)
 (shared : template_split_shared_request (split_local (request_infer Γ t)) = true)
 (computed : template_immediate_type declarations Γ t = Some A) :
 graph body (split_local (request_infer Γ t)) (Some A).
Proof.
 apply (orec_returns_graph body (split_local (request_infer Γ t))); try template_split_unfold backend.
 change (orec_returns body (@template_split_body declarations universes backend (split_local (request_infer Γ t))) (Some A)).
 rw (@template_split_body_step declarations universes backend _ shared).
 change (exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer Γ t) (Some A)).
 destruct t; cbn [template_partial_immediate_reader] in immediate; try contradiction.
 all: try match type of immediate with ex _ => destruct immediate as [indices indices_ready] end.
 all: cbn [template_immediate_type] in computed.
 all: cbn [TemplatePartial.p_infer_step TemplatePartial.action_bind
   TemplatePartial.lift_option orec_bind].
 all: try (rw indices_ready in computed |- *).
 all: repeat match type of computed with
   | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate computed
   end.
 all: try (rw computed; constructor).
 all: try (injection computed as <-); constructor.
Qed.
End Immediate.

Section Sources.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).
Lemma template_split_infer_source_rel Γ i d :
 nth_error Γ i = Some d ->
 graph (@template_split_body declarations universes backend)
   (split_local (request_infer (trans_local Γ) (trans (tRel i))))
   (Some (trans (lift0 (S i) d.(decl_type)))).
Proof.
 intro found. apply (orec_returns_graph _ (split_local (request_infer (trans_local Γ) (trans (tRel i))))); try template_split_unfold backend.
 try template_split_unfold backend.
 change (exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type))))).
 cbn [TemplatePartial.p_infer_step trans].
 rw /trans_local nth_error_map found /= /trans_decl /= trans_lift.
 constructor.
Qed.
Lemma template_split_infer_source_constant Γ kn cb inst :
 declared_constant Σ kn cb ->
 graph (@template_split_body declarations universes backend)
   (split_local (request_infer (trans_local Γ) (trans (tConst kn inst))))
   (Some (trans cb.(cst_type)@[inst])).
Proof.
 intro declared. apply (orec_returns_graph _ (split_local (request_infer (trans_local Γ) (trans (tConst kn inst))))); try template_split_unfold backend.
 try template_split_unfold backend.
 change (exec
   (TemplatePartial.p_infer_step declarations universes TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type))))).
 cbn [TemplatePartial.p_infer_step trans TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_view_constant _ _ translated kn cb declared).
 rw trans_subst_instance. constructor.
Qed.

Lemma template_split_case_reader Γ ci p c brs md id T
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : T) :
 graph body (split_local (request_infer (trans_local Γ) (trans (tCase ci p c brs))))
   (Some (trans (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c))).
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 pose proof (same := declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')).
 destruct same as [-> ->].
 destruct (template_view_eliminable _ _ translated _ _ _ declared'
   (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared'))
   as [rawmd [rawid [[block body'] lookup]]].
 apply (template_split_immediate_inference declarations universes (trans_local Γ)
   (trans (tCase ci p c brs)) _).
 - eexists. reflexivity.
 - reflexivity.
 - rw /template_immediate_type /= lookup.
   exact (template_case_motive_application wfΣ declared' scrutinee side block body').
Qed.


Definition template_split_reader_model : template_reader_model (Σ := Σ).
Proof.
 refine {| reader_head := fun Γ t h => graph body
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans h));
   reader_infer := fun Γ f T => graph body
     (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T));
   reader_spine := fun Γ T args R => exec
     (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ) (trans T)
       (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)) |}.
 - intros Γ f T declared. destruct declared.
   + now apply template_split_infer_source_rel.
   + now apply template_split_infer_source_constant.
 - intros Γ T. constructor.
 - intros Γ T nb sc sd D E a args R exposed rest.
   apply (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_apply_type_cons declarations universes (model := template_backend_local_model declarations universes))
     with (na := nb) (dom := trans D) (cod := trans E).
   + exact exposed.
   + rw -(trans_subst E [a.(aa_arg)] 0). exact rest.
 - intros Γ na sa sb A B f a T nb sc sd D E inferred exposed.
   cbn [trans]. rw trans_subst.
   exact (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApp declarations universes (model := template_backend_local_model declarations universes)
     _ _ _ _ _ _ _ inferred exposed).
 - intros Γ p u pars s c X md id cd pd v args declared count read W exposed hs.
   pose proof (eW := principal_trans_strip W). rw hs in eW. cbv beta in exposed. rw -eW in exposed.
   exact (TemplateConversionPartialProofs.TemplateConversionPartialReaderProgress.template_generic_infer_projection translated universes
     (model := template_backend_local_model declarations universes) _ _ _ _ _ _ _ _ _ _ _ _ _
     declared count read exposed).
 - intros. eapply template_split_case_reader; eassumption.
 - intros Γ ds idx decl selected.
   apply (template_split_immediate_inference declarations universes (trans_local Γ)
     (trans (tFix ds idx)) _ I eq_refl).
   exact (template_immediate_trans_fix declarations Γ ds idx decl selected).
 - intros Γ h T args R inferred applied.
   rw trans_mkApps.
   exact (TemplateConversionPartialProofs.TemplateConversionPartialInference.template_generic_infer_mkApps declarations universes (model := template_backend_local_model declarations universes)
     _ _ _ _ _ inferred applied).
Defined.
End Sources.

Section CertifiedReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Let model := template_split_reader_model wfΣ translated universes.

(** Every recursive exposure uses a strict subcertificate in the shared
    forest. The inferred type and the retained trace are chosen together. *)
Theorem template_split_certified_neutral_reader Γ f n A s
 (cert : C.deep_neutral Σ Γ f n A s) :
 {T : term & {source : template_principal_source (Σ := Σ) Γ f T &
   (Σ ⨾ Γ ⊢ f : T) *
   {W : term & {s0 : sort & principal_exposure W A s0 s *
   {trace : C.whred Σ Γ T W &
     ((Σ ⨾ Γ ⊢ T : tSort s0) * (csize trace < csize cert)) *
     (forall evidence : template_partial_evidence (Σ := Σ),
       csize cert <= comparison_forest_size evidence.1 ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_partial_evidence_lt
           (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query))
           evidence ->
         forall u, Σ ⨾ Δ ⊢ U : tSort u ->
         graph body (split_local (request_whnf (trans_local Δ) (trans U)))
           (Some (trans query.(head_task_end)))) ->
       graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T)))}}}}}.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ f n A s cert)
   as [T [source typed]].
 destruct (template_model_reader wfΣ hNorm hInj model _ cert _ source)
   as [W [s0 [ex [trace [[sorted lower] read]]]]].
 exists T, source. split; [exact typed|].
 exists W, s0. split; [exact ex|]. exists trace. split; [exact (sorted, lower)|].
 intros evidence bounded earlier.
 apply (read _ bounded). intros Δ U query smaller.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact smaller.
Qed.

Theorem template_split_certified_spine_reader Γ h T args n R
 (cert : C.deep_spine Σ Γ h T args n R) evidence
 (bounded : csize cert <= comparison_forest_size evidence.1)
 (earlier : forall Δ U (query : template_head_task (Σ := Σ) Δ U),
   template_partial_evidence_lt
     (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
   forall u, Σ ⨾ Δ ⊢ U : tSort u ->
   graph body (split_local (request_whnf (trans_local Δ) (trans U)))
     (Some (trans query.(head_task_end)))) :
 orec_returns body (template_split_import
   (TemplatePartial.p_apply_type TemplatePartial.call_whnf
     (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args))) (Some (trans R)).
Proof.
 destruct (template_model_spine_reader wfΣ hNorm hInj model _ cert R
   (template_certified_spine_source _ cert)) as [same run].
 apply (run _ bounded). intros Δ U query lower.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact lower.
Qed.
End CertifiedReaders.
End TemplateConversionTwoContextsReader.

(** * [TemplateConversionTwoContextsRelevance] *)
Module TemplateConversionTwoContextsRelevance.
Arguments existT {A P}.
(** Supplied sorts are observed only through proof irrelevance. Relabeling
    those sorts preserves finite executions, including function eta calls. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph PartialFixpoint.
Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section BindEdge.
Context {A : Type} {B : A -> Type} (f : forall a, orec A B (B a)).
Lemma template_orec_bind_edge {X a} (tree : orec A B X)
 (k : X -> orec A B (B a)) x child :
 orec_returns f tree x -> orec_lt f child (k x) ->
 orec_lt f child (orec_bind tree k).
Proof.
 intro execution. induction execution; cbn; intro lower.
 - exact lower.
 - eapply guard_lt. apply IHexecution. exact lower.
 - eapply rec_lt; [exact H|]. apply IHexecution. exact lower.
Qed.
End BindEdge.

Section Relevance.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_bind_none {X Y} (tree : TemplateSplit.action X)
 (k : X -> TemplateSplit.action Y) :
 exec tree None -> exec (TemplateSplit.bind tree k) None.
Proof.
 intro failed. unfold TemplateSplit.bind.
 eapply orec_returns_bind; [exact failed|constructor].
Qed.

Lemma template_split_bind_inv {X Y} (tree : TemplateSplit.action X)
 (k : X -> TemplateSplit.action Y) result :
 exec (TemplateSplit.bind tree k) result ->
 (exec tree None /\ result = None) \/
 exists x, exec tree (Some x) /\ exec (k x) result.
Proof.
 intro execution.
 destruct (orec_returns_bind_inv body tree _ result execution) as [[x|] [first last]].
 - right. exists x. exact (conj first last).
 - left. split; [exact first|].
   symmetry. exact (orec_returns_ret_inv body None result last).
Qed.

(** Transport the continuation without copying its dependent evidence into
    separate failure/success branches in each caller. *)
Lemma template_split_bind_transport {X Y} (tree : TemplateSplit.action X)
 (k k' : X -> TemplateSplit.action Y) result :
 (forall x, exec tree (Some x) -> exec (k x) result -> exec (k' x) result) ->
 exec (TemplateSplit.bind tree k) result -> exec (TemplateSplit.bind tree k') result.
Proof.
 intros next execution.
 destruct (template_split_bind_inv _ _ _ execution)
   as [[failed ->]|[x [first rest]]].
 - apply template_split_bind_none. exact failed.
 - eapply template_backend_bind; [exact first|exact (next x first rest)].
Qed.

Lemma template_split_call_inv q result :
 exec (o_rec q o_ret) result -> graph body q result.
Proof.
 intro execution.
 destruct (orec_returns_call_inv body q o_ret result execution) as [value [called returned]].
 apply (orec_returns_ret_inv body) in returned. now subst result.
Qed.

Lemma template_split_bind_edge {X Γ A s Δ B r t u}
 (tree : TemplateSplit.action X) (k : X -> TemplateSplit.action bool) x child :
 exec tree (Some x) ->
 @orec_lt _ _ body (split_compare Γ A s Δ B r t u) child (k x) ->
 @orec_lt _ _ body (split_compare Γ A s Δ B r t u) child (TemplateSplit.bind tree k).
Proof.
 intros first next. unfold TemplateSplit.bind.
 eapply (@template_orec_bind_edge template_split_request template_split_response body
   (option X) (split_compare Γ A s Δ B r t u)); [exact first|exact next].
Qed.

Definition template_split_relevance_statement q : Prop :=
 match q with
 | split_compare Γ A s Δ B r t u => forall result,
   graph body (split_compare Γ A s Δ B r t u) result -> forall s' r',
   Sort.is_sprop s = Sort.is_sprop s' -> Sort.is_sprop r = Sort.is_sprop r' ->
   graph body (split_compare Γ A s' Δ B r' t u) result
 | _ => True
 end.

Lemma template_split_relevance_accessible q :
 Acc (partial_lt body) q -> template_split_relevance_statement q.
Proof.
 intro accessible. induction accessible as [q edges earlier].
 destruct q as [q|Γ A s Δ B r t u|Γ Δ t u]; try exact I.
 intros result execution s' r' left_flag right_flag.
 apply orec_graph_returns in execution.
 change (orec_returns body (@template_split_body declarations universes backend
   (split_compare Γ A s Δ B r t u)) result) in execution.
 rw (@template_split_body_step declarations universes backend (split_compare Γ A s Δ B r t u) eq_refl) in execution.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u) result) in execution.
 apply (orec_returns_graph body (split_compare Γ A s' Δ B r' t u)); try template_split_unfold backend.
 try template_split_unfold backend.
 change (exec (TemplateSplit.compare_step declarations universes Γ A s' Δ B r' t u) result).
 unfold TemplateSplit.compare_step in execution |- *.
 destruct (template_partial_shortcut t u) eqn:shortcut; [exact execution|].
 rw -left_flag -right_flag.
 destruct (Sort.is_sprop s && Sort.is_sprop r) eqn:irrelevant; [exact execution|].
 destruct (template_native_disjoint t u) eqn:binary in execution |- *; [exact execution|].
 eapply template_split_bind_transport; [|exact execution].
 intros left_type exposed_left rest.
 eapply template_split_bind_transport; [|exact rest].
 intros right_type exposed_right rest'.
 (* Only the product/product branch observes the supplied sorts. *)
 destruct left_type; try exact rest'.
 destruct right_type; try exact rest'.
 destruct (eqb (binder_relevance na) (binder_relevance na0)) eqn:names; [|exact rest'].
 eapply template_split_bind_transport; [|exact rest'].
 intros f headed_left rest''.
 eapply template_split_bind_transport; [|exact rest''].
 intros g headed_right tail.
 apply template_backend_compare.
 set (child := split_compare (Ast.Env.vass na left_type1 :: Γ) left_type2 s
   (Ast.Env.vass na0 right_type1 :: Δ) right_type2 r
   (Ast.mkApps (Ast.lift 1 0 f) [Ast.tRel 0])
   (Ast.mkApps (Ast.lift 1 0 g) [Ast.tRel 0])).
 assert (lower : partial_lt body child (split_compare Γ A s Δ B r t u)).
 { unfold partial_lt, body.
   rw (@template_split_body_step declarations universes backend
     (split_compare Γ A s Δ B r t u) eq_refl).
   change (@orec_lt _ _ body (split_compare Γ A s Δ B r t u) child
     (TemplateSplit.compare_step declarations universes Γ A s Δ B r t u)).
   unfold TemplateSplit.compare_step. rw shortcut irrelevant binary.
   eapply template_split_bind_edge; [exact exposed_left|].
   eapply template_split_bind_edge; [exact exposed_right|].
   cbn [binder_relevance]. rw names.
   eapply template_split_bind_edge; [exact headed_left|].
   eapply template_split_bind_edge; [exact headed_right|].
   exact (@top_lt template_split_request template_split_response body
     (split_compare Γ A s Δ B r t u) child o_ret). }
 apply (earlier child lower result).
 - exact (template_split_call_inv child result tail).
 - exact left_flag.
 - exact right_flag.
Qed.

Theorem template_split_compare_relevance Γ A s Δ B r s' r' t u result :
 Sort.is_sprop s = Sort.is_sprop s' -> Sort.is_sprop r = Sort.is_sprop r' ->
 graph body (split_compare Γ A s Δ B r t u) result ->
 graph body (split_compare Γ A s' Δ B r' t u) result.
Proof.
 intros left_flag right_flag execution.
 apply (template_split_relevance_accessible (split_compare Γ A s Δ B r t u)
   (partial_lt_acc body _ (ex_intro _ result execution)) result execution s' r' left_flag right_flag).
Qed.
End Relevance.
End TemplateConversionTwoContextsRelevance.

(** * [TemplateConversionTwoContextsTelescopes] *)
From MetaRocq.PCUIC Require PCUICCtxInst PCUICContextSubst.
Module TemplateConversionTwoContextsTelescopes.
Arguments existT {A P}.
(** Dependent telescope comparison uses the certificates for each operand's
    instantiated arguments. Accumulated substitutions stay on their own side. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICContextSubst.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionAgreements.TemplateConversionPositive TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_args_reindex {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 Γ args tel tel' n (same : tel = tel') (cert : C.deep_args Σ Γ args tel n) :
 {cert' : C.deep_args Σ Γ args tel' n &
   certified_derivation_size _ cert' = certified_derivation_size _ cert}.
Proof. subst tel'. exists cert. reflexivity. Qed.

Definition template_split_telescope_relevances (tel : context) : Prop :=
 Forall (fun d => d.(decl_body) = None ->
   Sort.is_sprop (template_relevance_sort d.(decl_name).(binder_relevance)) =
     Sort.is_sprop d.(decl_sort)) tel.

Lemma template_split_telescope_relevances_typed {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 tel : forall Γ, wf_local Σ (Γ ,,, List.rev tel) -> template_split_telescope_relevances tel.
Proof.
 induction tel as [|d tel ih]; intros Γ typed; [constructor|].
 cbn [List.rev] in typed. unfold app_context in typed. rw -app_assoc in typed.
 constructor.
 - intro assumption. destruct d as [na [b|] A s]; [discriminate|].
   exact (template_binder_relevance_sort
     (All_local_env_tip (All_local_env_app_inv typed).1).2).
 - exact (ih (Γ ,, d) typed).
Qed.

Section Walk.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (Γ Δ : context) (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Variable earlier_values : forall a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r),
 csize left + csize right < comparison_forest_size evidence.1 ->
 exists answer, graph body
   (split_compare (trans_local Γ) (trans A) s (trans_local Δ) (trans B) r
     (trans a) (trans b)) (Some answer).
End Walk.
End TemplateConversionTwoContextsTelescopes.

(** * [TemplateConversionTwoContextsDeclaredArguments] *)
From MetaRocq.PCUIC Require PCUICLiftSubst PCUICAnnotatedBeta.
Module TemplateConversionTwoContextsDeclaredArguments.
Arguments existT {A P}.
(** Bare inductive and constructor heads expose their declaration's products.
    Their arguments are certified by [deep_args], without a typing derivation
    for the unsaturated PCUIC head. Local definitions are reduced on each side
    independently before selecting the next argument certificate. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICCtxInst PCUICContextSubst PCUICAnnotatedBeta PCUICConversionBoundary.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsReader TemplateConversionTwoContextsNeutral TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionBlock TemplateConversionSimulations.TemplateConversionGlobalSoundness PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_telescope_relevances_subst values k tel :
 template_split_telescope_relevances tel ->
 template_split_telescope_relevances (subst_telescope values k tel).
Proof.
 induction tel as [|[na [b|] A s] tel ih] in k |- *; intro flags.
 - constructor.
 - rw subst_telescope_cons. constructor.
   + discriminate.
   + apply ih. exact (Forall_inv_tail flags).
 - rw subst_telescope_cons. constructor.
   + exact (Forall_inv flags).
   + apply ih. exact (Forall_inv_tail flags).
Qed.

Lemma template_split_subst_products value tel s T :
 subst0 [value] (it_mkProd_or_LetIn (List.rev tel) s T) =
 it_mkProd_or_LetIn (List.rev (subst_telescope [value] 0 tel)) s
   (subst [value] #|tel| T).
Proof.
 rw subst_it_mkProd_or_LetIn rev_subst_telescope List.length_rev Nat.add_0_r.
 reflexivity.
Qed.

Section Views.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_split_whnf_let Γ na value A t result :
 graph body (split_local (request_whnf Γ (Ast.subst0 [value] t))) result ->
 graph body (split_local (request_whnf Γ (Ast.tLetIn na value A t))) result.
Proof.
 intro child.
 apply (orec_returns_graph body (split_local (request_whnf Γ (Ast.tLetIn na value A t)))); try template_split_unfold backend.
 try template_split_unfold backend.
 change (orec_returns body
   (o_rec (split_local (request_whnf Γ (Ast.subst0 [value] t))) o_ret) result).
 apply template_backend_call. exact child.
Qed.

Lemma template_split_arguments_zeta_left Γ Δ na value A t B xs ys answer :
 orec_returns body
   (TemplateSplit.arguments Γ Δ (Ast.subst0 [value] t) B xs ys) (Some answer) ->
 orec_returns body
   (TemplateSplit.arguments Γ Δ (Ast.tLetIn na value A t) B xs ys) (Some answer).
Proof.
 destruct xs as [|x xs], ys as [|y ys]; try exact (fun ready => ready).
 cbn [TemplateSplit.arguments]. intro ready.
 destruct (template_split_bind_inv declarations universes _ _ _ ready)
   as [[failed impossible]|[exposed [head rest]]]; [discriminate impossible|].
 eapply template_backend_bind; [|exact rest].
 apply template_backend_head, template_split_whnf_let.
 exact (template_split_call_inv declarations universes
   (split_local (request_whnf Γ (Ast.subst0 [value] t))) (Some exposed) head).
Qed.

Record template_split_declared_argument_view Γ a args tel n
 (source : C.deep_args Σ Γ (a :: args) tel n) s T := {
 declared_argument_name : aname;
 declared_argument_sort : sort;
 declared_argument_domain : term;
 declared_argument_tail : context;
 declared_argument_result : term;
 declared_argument_form : normal_form;
 declared_argument_domain_form : normal_form;
 declared_argument_tail_form : normal_form;
 declared_argument_head : graph body
   (split_local (request_whnf (trans_local Γ)
     (trans (it_mkProd_or_LetIn (List.rev tel) s T))))
   (Some (Ast.tProd declared_argument_name (trans declared_argument_domain)
     (trans (it_mkProd_or_LetIn (List.rev declared_argument_tail) s declared_argument_result))));
 declared_argument_relevance :
   Sort.is_sprop (template_relevance_sort declared_argument_name.(binder_relevance)) =
   Sort.is_sprop declared_argument_sort;
 declared_argument_tail_relevances : template_split_telescope_relevances declared_argument_tail;
 declared_argument_certificate : C.deep_normal Σ Γ a declared_argument_form
   declared_argument_domain declared_argument_domain_form declared_argument_sort;
 declared_argument_rest : C.deep_args Σ Γ args
   (subst_telescope [a] 0 declared_argument_tail) declared_argument_tail_form;
 declared_argument_smaller :
   csize declared_argument_certificate + csize declared_argument_rest < csize source
}.

Lemma template_split_declared_argument_view_bounded budget :
 forall Γ a args tel n (source : C.deep_args Σ Γ (a :: args) tel n) s T,
 csize source <= budget -> template_split_telescope_relevances tel ->
 template_split_declared_argument_view Γ a args tel n source s T.
Proof.
 induction budget as [|budget ih]; intros Γ a args tel n source s T bounded flags.
 - depelim source; cbn [certified_derivation_size C.certified_derivation_rec] in bounded; lia.
 - depelim source.
   + refine {| declared_argument_name := na; declared_argument_sort := s;
       declared_argument_domain := A; declared_argument_tail := Δ;
       declared_argument_result := T; declared_argument_certificate := source2;
       declared_argument_rest := source3 |}.
     * cbn [List.rev]. rw it_mkProd_or_LetIn_app.
       apply template_backend_whnf_product.
     * exact (Forall_inv flags eq_refl).
     * exact (Forall_inv_tail flags).
     * change (csize source2 + csize source3 <
         S (csize source1 + csize source2 + csize source3)). lia.
   + assert (tail_bound : csize source <= budget).
     { change (S (csize source) <= S budget) in bounded. lia. }
     destruct (ih Γ a args _ _ source s0 (subst [b] #|Δ| T) tail_bound
       (template_split_telescope_relevances_subst [b] 0 Δ (Forall_inv_tail flags)))
       as [nb r D tail R nx nD ns exposed relevance remaining argument rest smaller].
     refine {| declared_argument_name := nb; declared_argument_sort := r;
       declared_argument_domain := D; declared_argument_tail := tail;
       declared_argument_result := R; declared_argument_certificate := argument;
       declared_argument_rest := rest |}.
     * cbn [List.rev]. rw it_mkProd_or_LetIn_app.
       apply template_split_whnf_let.
       rw -(trans_subst _ [b] 0) template_split_subst_products.
       exact exposed.
     * exact relevance.
     * exact remaining.
     * change (csize argument + csize rest < S (csize source)). lia.
Qed.

Lemma template_split_declared_argument_view_of Γ a args tel n
 (source : C.deep_args Σ Γ (a :: args) tel n) s T :
 template_split_telescope_relevances tel ->
 template_split_declared_argument_view Γ a args tel n source s T.
Proof.
 apply (template_split_declared_argument_view_bounded (csize source)); reflexivity.
Qed.
End Views.

Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (Γ Δ : context) (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Variable earlier_values : forall a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r),
 csize left + csize right < comparison_forest_size evidence.1 ->
 exists answer, graph body
   (split_compare (trans_local Γ) (trans A) s (trans_local Δ) (trans B) r
     (trans a) (trans b)) (Some answer).
End Arguments.

Section DeclaredReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_infer_bare_inductive Γ ind inst md id
 (declared : declared_inductive Σ ind md id) :
 graph body (split_local (request_infer (trans_local Γ) (Ast.tInd ind inst)))
   (Some (trans (it_mkProd_or_LetIn (ind_telescope md id inst)
     (Sort.super id.(ind_sort)@[inst]) (tSort id.(ind_sort)@[inst])))).
Proof using wfΣ translated backend source_reader gc pc pst gcc.
 rw -(template_inductive_arity wfΣ declared).
 eapply template_view_inductive_reader. exact declared.
Qed.

Lemma template_split_infer_bare_constructor Γ ind k inst md id cd
 (declared : declared_constructor Σ (ind, k) md id cd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
 graph body (split_local (request_infer (trans_local Γ) (Ast.tConstruct ind k inst)))
   (Some (trans (it_mkProd_or_LetIn (cstr_telescope ind md cd inst)
     id.(ind_sort)@[inst]
     (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd)@[inst]))).
Proof.
 rw -(template_constructor_arity wfΣ declared).
 eapply template_backend_constructor_reader; eassumption.
Qed.
End DeclaredReaders.

Section Applications.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
End Applications.

Section GlobalHeads.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
End GlobalHeads.

Section GlobalArguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations)
 (Γ Δ : context) (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Variable earlier_values : forall a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r),
 csize left + csize right < comparison_forest_size evidence.1 ->
 exists answer, graph body
   (split_compare (trans_local Γ) (trans A) s (trans_local Δ) (trans B) r
     (trans a) (trans b)) (Some answer).

End GlobalArguments.
End TemplateConversionTwoContextsDeclaredArguments.

(** * [TemplateConversionTwoContextsFunctions] *)
From MetaRocq.SafeChecker Require TemplateConversionComparisonRanks.
Module TemplateConversionTwoContextsFunctions.
Arguments existT {A P}.
(** Function comparison follows each source's own eta-body certificate.
    Operands are exposed before entering the two binder contexts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionFoundations.TemplateConversionComparison TemplateConversionPrincipalReaders.TemplateConversionOriginPrefixes TemplateConversionAgreements.TemplateConversionPositive TemplateConversionComparisonRanks.TemplateConversionSingletonProgress PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance.
Import Util Partial PFix.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Functions.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Lemma template_split_retained_stopped_head (p : view_problem (Σ := Σ)) certificate evidence
 (value : p.(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop p.(problem_sort) = false)
 (represented : view_problem_represents p certificate)
 (bounded : comparison_certificate_size certificate <= comparison_forest_size evidence.1)
 (normal : ∥ C.whnf Σ p.(problem_context) p.(problem_left) ∥)
 (earlier : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, Σ ⨾ Γ ⊢ t : T -> is_relevant typing Σ Γ T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end)))) :
 graph body (split_local (request_whnf (trans_local p.(problem_context)) (trans p.(problem_left))))
   (Some (trans p.(problem_left))).
Proof.
 destruct (template_partial_problem_head p certificate value nonproof represented) as [query smaller].
 assert (lower : template_partial_evidence_lt
   (template_task_forest (task_head _ _ query), template_task_syntax (task_head _ _ query)) evidence).
 { left. cbn [fst]. rw template_task_forest_size. cbn [template_task_certificate]. lia. }
 destruct p.(problem_left_typed) as [typed].
 destruct p.(problem_type_sorted) as [sorted].
 pose proof (execution := earlier _ _ query lower _ typed
   ltac:(exists p.(problem_sort); split; [exact sorted|constructor; clear -nonproof; destruct p.(problem_sort); first [reflexivity|discriminate nonproof]])).
 destruct normal as [normal].
 pose proof (same := whnf_reduct_unique wfΣ hNorm hInj query.(head_task_red) query.(head_task_stop)
   (C.dn_red_refl Σ _ _) normal).
 now rw same in execution.
Qed.
End Functions.
End TemplateConversionTwoContextsFunctions.

(** * [TemplateConversionTwoContextsArgumentAgreement] *)
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICSafeConversionView.
Module TemplateConversionTwoContextsArgumentAgreement.
Arguments existT {A P}.
(** Accepted dependent arguments extend the relation between substitutions.
    Each recursive request retains the right argument's own context and type;
    the common typing needed by declarative conversion is proof-only data. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICCtxInst PCUICContextSubst PCUICLiftSubst.
Import PCUICSubstCongr PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICConversionCongruence TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsFunctions TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsDeclaredArguments TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionAgreements.TemplateConversionCaseTelescope PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_value_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations)
 `{backend : template_split_backend declarations (template_universes Σ)} (p : origin_view_problem (Σ := Σ)) : Prop :=
 exists answer, graph (@template_split_body declarations (template_universes Σ) backend)
   (split_compare (trans_local p.(origin_request).(problem_context))
     (trans p.(origin_request).(problem_type)) p.(origin_request).(problem_sort)
     (trans_local p.(request_origin).(origin_context))
     (trans p.(request_origin).(origin_type)) p.(request_origin).(origin_sort)
     (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right))) (Some answer) /\
   (answer = true <->
     ∥ Σ ⨾ p.(origin_request).(problem_context) ⊢
       p.(origin_request).(problem_left) ≡ p.(origin_request).(problem_right) :
       p.(origin_request).(problem_type) ∥).

Lemma template_native_disjoint_shortcut_false left right :
 template_native_disjoint left right = true -> template_partial_shortcut left right = false.
Proof.
 intro binary. destruct (template_native_disjoint_spec _ _ binary)
   as [ind [a [b [-> [-> different]]]]].
 assert (same : TemplateSyntaxEquality.eqb_template_term (Ast.tNat ind a) (Ast.tNat ind b) = false).
 { destruct (TemplateSyntaxEquality.eqb_template_term_spec (Ast.tNat ind a) (Ast.tNat ind b)) as [equal|unequal];
     [exfalso; apply different; now injection equal|reflexivity]. }
 change ((if TemplateSyntaxEquality.eqb_template_term (Ast.tNat ind a) (Ast.tNat ind b) then true else false) = false).
 now rw same.
Qed.

Lemma template_backend_compare_native declarations universes
 `{backend : template_split_backend declarations universes} Γ A s Δ B r left right
 (nonproof : Sort.is_sprop s && Sort.is_sprop r = false)
 (binary : template_native_disjoint left right = true) :
 graph (@template_split_body declarations universes backend)
   (split_compare Γ A s Δ B r left right) (Some false).
Proof.
 apply (orec_returns_graph _ (split_compare Γ A s Δ B r left right)).
 template_split_unfold backend.
 change (orec_returns (@template_split_body declarations universes backend)
   (TemplateSplit.compare_step declarations universes Γ A s Δ B r left right) (Some false)).
 unfold TemplateSplit.compare_step.
 rw (template_native_disjoint_shortcut_false _ _ binary) nonproof binary. constructor.
Qed.

Lemma template_split_native_value_agreement {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : C.DeepNormalizationIn Σ) declarations
 `{backend : template_split_backend declarations (template_universes Σ)}
 (parent : origin_view_problem (Σ := Σ))
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (binary : template_native_disjoint (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = true) :
 template_split_value_agreement declarations parent.
Proof.
 exists false. split.
 - apply template_backend_compare_native; [now rw nonproof|exact binary].
 - split; [discriminate|]. intros [converted]. exfalso.
   destruct parent.(origin_request).(problem_left_typed) as [left].
   destruct parent.(origin_request).(problem_right_typed) as [right].
   exact (template_native_disjoint_not_convertible wfΣ hNorm hInj hHeads
     _ _ _ _ left right binary converted).
Qed.

Lemma template_split_shortcut_answer declarations universes
 `{backend : template_split_backend declarations universes} Γ A s Δ B r a b answer
 (computed : graph (@template_split_body declarations universes backend)
   (split_compare Γ A s Δ B r a b) (Some answer))
 (shortcut : template_partial_shortcut a b = true) : answer = true.
Proof.
 pose proof (accepted := template_backend_compare_shortcut declarations universes
   Γ A s Δ B r a b shortcut).
 pose proof (graph_functional (@template_split_body declarations universes backend)
   (split_compare Γ A s Δ B r a b) _ _ computed accepted) as same.
 now injection same.
Qed.

(** Irrelevance is decided before inspecting either term or assigned type. *)
Lemma template_split_irrelevant_value_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : C.DeepNormalizationIn Σ)
 declarations
 `{backend : template_split_backend declarations (template_universes Σ)} (p : origin_view_problem (Σ := Σ))
 (proof_sort : Sort.is_sprop p.(origin_request).(problem_sort) = true) :
 template_split_value_agreement declarations p.
Proof.
 assert (own_proof : Sort.is_sprop p.(request_origin).(origin_sort) = true).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) p.(request_origin)). exact proof_sort. }
 exists true. split.
 - apply (orec_returns_graph _ (split_compare _ _ _ _ _ _ _ _)); try template_split_unfold backend.
   try template_split_unfold backend.
 change (orec_returns (@template_split_body declarations (template_universes Σ) backend)
     (TemplateSplit.compare_step declarations (template_universes Σ)
       (trans_local p.(origin_request).(problem_context))
       (trans p.(origin_request).(problem_type)) p.(origin_request).(problem_sort)
       (trans_local p.(request_origin).(origin_context))
       (trans p.(request_origin).(origin_type)) p.(request_origin).(origin_sort)
       (trans p.(origin_request).(problem_left)) (trans p.(origin_request).(problem_right))) (Some true)).
   unfold TemplateSplit.compare_step. rw proof_sort own_proof.
   destruct (template_partial_shortcut _ _); constructor.
 - split; [intro accepted|reflexivity].
   destruct p.(origin_request).(problem_left_typed) as [left].
   destruct p.(origin_request).(problem_right_typed) as [right].
   destruct p.(origin_request).(problem_type_sorted) as [sorted].
   apply sq. apply conv_PI; [exact left|exact right|].
   exists p.(origin_request).(problem_sort). split; [exact sorted|].
   constructor. destruct p.(origin_request).(problem_sort); try discriminate proof_sort; reflexivity.
Qed.

Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations)
 (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

Variable earlier : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence ->
 template_split_value_agreement declarations child.

(** The two retained certificates themselves witness the smaller request.
    No normalization is performed after transporting the right typing. *)
Theorem template_split_retained_argument_agreement Γ Δ a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (common : ∥ Σ ⨾ Γ ⊢ b : A ∥) (sorts : relevance_of_sort s = relevance_of_sort r)
 (smaller : csize left + csize right < comparison_forest_size evidence.1) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans A) s (trans_local Δ) (trans B) r
     (trans a) (trans b)) (Some answer) /\
   (answer = true <-> ∥ Σ ⨾ Γ ⊢ a ≡ b : A ∥).
Proof.
 pose (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ left).
 pose (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ right).
 pose (sortedL := C.deep_type_has_type Σ _ _ _ _
   (C.deep_normal_boundary Σ _ _ _ _ _ _ left)).
 pose (sortedR := C.deep_type_has_type Σ _ _ _ _
   (C.deep_normal_boundary Σ _ _ _ _ _ _ right)).
 pose (request := {| problem_context := Γ; problem_left := a; problem_right := b;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := sq typedL; problem_right_typed := common;
   problem_type_sorted := sq sortedL |}).
 pose (origin := @Build_view_problem_origin cf gc Σ request Δ B r
   (sq typedR) (sq sortedR) contexts sorts).
 pose (child := {| origin_request := request; request_origin := origin |}).
 pose (forest := [pack_comparison_certificate left; pack_comparison_certificate right]).
 assert (represented : template_partial_represents (partial_comparison (simulation_value child)) (forest, 0)).
 { split; [|reflexivity].
   exists (pack_comparison_certificate left), (pack_comparison_certificate right).
   split; [reflexivity|]. split.
   - left. exists s, na, nA, left. split; reflexivity.
   - left. exists r, nb, nB, right. split; reflexivity. }
 assert (lower : template_partial_evidence_lt (forest, 0) evidence).
 { left. change (csize left + (csize right + 0) < comparison_forest_size evidence.1). lia. }
 exact (earlier child (forest, 0) eq_refl represented lower).
Qed.

(** [right_common] is obtained from the right argument walk in the left
    declaration's telescope. The earlier accepted arguments relate its
    substitution to the left one; the retained right certificate may still
    have a different own type and context. *)
Theorem template_split_prefix_argument_agreement (wfΣ : wf Σ)
 Γ Δ Ξ values values' (binder : aname) A s a b B r nA nB na nb
 (left : C.deep_normal Σ Γ a na (subst0 values A) nA s)
 (right : C.deep_normal Σ Δ b nb B nB r)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (prefix : ∥ conv_subslet2 (Σ := Σ) Γ values values' Ξ Ξ ∥)
 (domain : ∥ Σ ⨾ Γ ,,, Ξ ⊢ A : tSort s ∥)
 (right_common : ∥ Σ ⨾ Γ ⊢ b : subst0 values' A ∥)
 (sorts : relevance_of_sort s = relevance_of_sort r)
 (smaller : csize left + csize right < comparison_forest_size evidence.1) :
 exists answer, graph body
   (split_compare (trans_local Γ) (trans (subst0 values A)) s
     (trans_local Δ) (trans B) r (trans a) (trans b)) (Some answer) /\
   (answer = true <-> ∥ Σ ⨾ Γ ⊢ a ≡ b : subst0 values A ∥) /\
   (answer = true -> ∥ conv_subslet2 (Σ := Σ) Γ (a :: values) (b :: values')
     (Ξ ,, vass binder s A) (Ξ ,, vass binder s A) ∥).
Proof.
 pose proof (common := prefix_right_head (sq wfΣ) prefix domain right_common).
 destruct (template_split_retained_argument_agreement Γ Δ a b _ B s r nA nB na nb
   left right contexts common sorts smaller) as [answer [computed correct]].
 exists answer. split; [exact computed|]. split; [exact correct|]. intro accepted.
 exact (prefix_extend (na := binder) prefix
   (sq (C.deep_normal_soundness Σ _ _ _ _ _ _ left)) right_common (proj1 correct accepted)).
Qed.
End Arguments.

(** Two types of one term have sorts of equal relevance; a view origin
    records it. *)
Lemma template_split_origin_sorts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : C.DeepNormalizationIn Σ) {Γ Δ b A B s r}
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (common : ∥ Σ ⨾ Γ ⊢ b : A ∥)
 (own : Σ ⨾ Δ ⊢ b : B) (sortedA : Σ ⨾ Γ ⊢ A : tSort s) (sortedB : Σ ⨾ Δ ⊢ B : tSort r) :
 relevance_of_sort s = relevance_of_sort r.
Proof.
 destruct contexts as [c], common as [cm].
 exact (PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj
   (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ cm (EC.ctx_moves_typing wfΣ c own)) sortedA
   (EC.ctx_moves_typing wfΣ c sortedB)).
Qed.

Lemma template_split_argument_relevance {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hNorm : C.DeepNormalizationIn Σ)
 Γ Δ a b A B s r nA nB na nb
 (left : C.deep_normal Σ Γ a na A nA s) (right : C.deep_normal Σ Δ b nb B nB r)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (common : ∥ Σ ⨾ Γ ⊢ b : A ∥) :
 Sort.is_sprop s = Sort.is_sprop r.
Proof.
 pose proof (template_split_origin_sorts wfΣ hInj hNorm contexts common
   (C.deep_normal_soundness Σ _ _ _ _ _ _ right)
   (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ left))
   (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ right))) as relevance.
 destruct s, r; cbv in relevance |- *; try reflexivity; discriminate relevance.
Qed.

Lemma template_split_relevance_sort_injective x y :
 Sort.is_sprop (template_relevance_sort x) = Sort.is_sprop (template_relevance_sort y) -> x = y.
Proof. destruct x, y; cbn; congruence. Qed.

Section PrefixWalk.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_universes Σ.
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).
Local Abbreviation conversion := (fun Ξ a b A => convSpec0 typing Σ Ξ  a b A).

Variable earlier : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence ->
 template_split_value_agreement declarations child.

(** The common telescope is used only for the conversion invariant. Runtime
    requests keep both original argument types and both original contexts. *)
Theorem template_split_declared_prefix_agreement tel :
 forall Ξ values values' args args' n m ownTel
 (left : C.deep_args Σ Γ args (subst_telescope values 0 tel) n)
 (right : C.deep_args Σ Δ args' ownTel m) s T r U,
 ∥ conv_subslet2 (Σ := Σ) Γ values values' Ξ Ξ ∥ ->
 ∥ wf_local Σ (Γ ,,, Ξ ,,, List.rev tel) ∥ ->
 ∥ ctx_inst (typing Σ) Γ args' (subst_telescope values' 0 tel) ∥ ->
 template_split_telescope_relevances ownTel ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (subst0 values (it_mkProd_or_LetIn (List.rev tel) s T)))
   (trans (it_mkProd_or_LetIn (List.rev ownTel) r U))
   (map trans args) (map trans args')) (Some answer) /\
   (answer = true <-> ∥ conv_ctx_inst conversion Γ args args' (subst_telescope values 0 tel) ∥) /\
   (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true) args args' -> answer = true).
Proof.
 induction tel as [|[binder [value|] A sd] tel ih];
   intros Ξ values values' args args' n m ownTel left right s T r U prefix local common relR bounded;
   destruct args as [|a args], args' as [|b args'].
 all: try solve [exists false; split; [constructor|split;
   [split; [discriminate|intros [walk];
      pose proof (All2_length (conv_ctx_inst_All2 walk)) as lengths; discriminate lengths]
   |intro shortcuts; depelim shortcuts]]].
 all: try solve [exists true; split; [constructor|split;
   [split; [intro accepted; apply sq; apply conv_ctx_inst_refl; exact (C.normal_derivation_typing Σ _ left)
     |intro converted; reflexivity]
   |intro shortcuts; reflexivity]]].
 - depelim left.
 - destruct (template_split_args_reindex _ _ _ _ _
     (subst_telescope_cons values 0 _ tel) left) as [source sizeL].
   cbn [map_decl] in source. depelim source.
   change (S (csize source) = csize left) in sizeL.
   destruct (template_split_args_reindex _ _ _ _ _
     (eq_sym (subst_app_telescope [subst0 values value] values 0 tel)) source)
     as [tailL tailSizeL].
   assert (tail_bound : csize tailL + csize right <= comparison_forest_size evidence.1).
   { rw tailSizeL. eapply Nat.le_trans; [|exact bounded]. rw -sizeL.
     apply Nat.add_le_mono; [apply Nat.le_succ_diag_r|reflexivity]. }
   destruct (ih (Ξ ,, vdef binder sd value A)
     (subst0 values value :: values) (subst0 values' value :: values')
     (a :: args) (b :: args') _ _ ownTel tailL right s T r U
     (prefix_extend_def (sq wfΣ) prefix (prefix_head_let local))
     (prefix_tail_wf local)
     (ctx_inst_prefix_move (ctx_inst_def_tail (ctx_inst_cons_move common))) relR tail_bound)
     as [answer [continued [sound shortcuts]]].
   exists answer. split.
   + rw template_telescope_product_cons.
     cbn [mkProd_or_LetIn subst0 subst trans].
     apply template_split_arguments_zeta_left.
     rw -(trans_subst _ [subst0 values value] 0).
     rw /subst1 -(subst_app_simpl [subst0 values value] values 0).
     exact continued.
   + split; [|exact shortcuts]. split.
     * intro accepted. apply conv_ctx_inst_cons_move.
       destruct (conv_ctx_inst_prefix_move (proj1 sound accepted)) as [walk].
       exact (sq (conv_ctx_inst_def _ _ binder sd (subst0 values value) (subst0 values A) _ _ _ walk)).
     * intro walk. apply (proj2 sound).
       exact (conv_ctx_inst_prefix_unmove (conv_ctx_inst_def_rest (conv_ctx_inst_cons_unmove walk))).
 - destruct (template_split_args_reindex _ _ _ _ _
     (subst_telescope_cons values 0 _ tel) left) as [source sizeL].
   cbn [map_decl] in source. depelim source.
   change (S (csize source1 + csize source2 + csize source3) = csize left) in sizeL.
   destruct (template_split_declared_argument_view_of declarations universes
     Δ b args' ownTel m right r U relR)
     as [nb sb B tailR UR ny nB ms exposedR relevanceR remainingR argumentR restR smallerR].
   assert (argument_lower : csize source2 + csize argumentR < comparison_forest_size evidence.1).
   { eapply Nat.lt_le_trans; [|exact bounded]. rw -sizeL. lia. }
   destruct (template_split_prefix_argument_agreement declarations evidence earlier wfΣ
     Γ Δ Ξ values values' binder A sd a b B sb _ _ _ _ source2 argumentR
     contexts prefix (prefix_head_sorted local) (ctx_inst_ass_head (ctx_inst_cons_move common))
     (template_split_origin_sorts wfΣ hInj hNorm contexts
       (prefix_right_head (sq wfΣ) prefix (prefix_head_sorted local)
         (ctx_inst_ass_head (ctx_inst_cons_move common)))
       (C.deep_normal_soundness Σ _ _ _ _ _ _ argumentR)
       (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ source2))
       (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argumentR)))
     argument_lower) as [answer [compared [correct extend]]].
   assert (argument : graph body (split_compare
     (trans_local Γ) (trans (subst0 values A)) (template_relevance_sort binder.(binder_relevance))
     (trans_local Δ) (trans B) (template_relevance_sort nb.(binder_relevance))
     (trans a) (trans b)) (Some answer)).
   { eapply template_split_compare_relevance.
     - symmetry. destruct local as [typed]. exact (prefix_head_relevance typed).
     - symmetry. exact relevanceR.
     - exact compared. }
   assert (names : eqb binder.(binder_relevance) nb.(binder_relevance) = true).
   { assert (same : binder.(binder_relevance) = nb.(binder_relevance)).
     { apply template_split_relevance_sort_injective.
     pose proof (related := template_split_argument_relevance wfΣ hInj hNorm
       Γ Δ a b _ B sd sb _ _ _ _ source2 argumentR contexts
       (prefix_right_head (sq wfΣ) prefix (prefix_head_sorted local)
         (ctx_inst_ass_head (ctx_inst_cons_move common)))).
     rw relevanceR. destruct local as [typed]. rw (prefix_head_relevance typed).
       exact related. }
     rw same ReflectEq.eqb_refl. reflexivity. }
   assert (shortcut_answer : template_partial_shortcut (trans a) (trans b) = true -> answer = true).
   { intro shortcut. exact (template_split_shortcut_answer declarations universes _ _ _ _ _ _ _ _ _ compared shortcut). }
   destruct answer.
   + destruct (template_split_args_reindex _ _ _ _ _
       (eq_sym (subst_app_telescope [a] values 0 tel)) source3) as [tailL tailSizeL].
     assert (tail_bound : csize tailL + csize restR <= comparison_forest_size evidence.1).
     { rw tailSizeL. eapply Nat.le_trans; [|exact bounded]. rw -sizeL.
       change (csize source3 + csize restR <=
         S (csize source1 + csize source2 + csize source3) + csize right). lia. }
     destruct (ih (Ξ ,, vass binder sd A) (a :: values) (b :: values')
       args args' _ _ _ tailL restR s T r (subst [b] #|tailR| UR)
       (extend eq_refl) (prefix_tail_wf local)
       (ctx_inst_prefix_move (ctx_inst_ass_tail (ctx_inst_cons_move common)))
       (template_split_telescope_relevances_subst [b] 0 tailR remainingR) tail_bound)
       as [last [continued [sound shortcuts]]].
     exists last. split.
     * rw template_telescope_product_cons.
       cbn [mkProd_or_LetIn subst0 subst trans map].
       eapply template_backend_arguments_cons;
         [apply template_backend_whnf_product|exact exposedR|exact names|exact argument|].
       rw -(trans_subst _ [a] 0) -(trans_subst _ [b] 0).
       rw /subst1 -(subst_app_simpl [a] values 0) template_split_subst_products.
       exact continued.
     * split.
       2: { intro all_shortcuts. depelim all_shortcuts. apply shortcuts. assumption. }
       split.
       -- intro accepted. apply conv_ctx_inst_cons_move.
          destruct (conv_ctx_inst_prefix_move (proj1 sound accepted)) as [walk].
          destruct (proj1 correct eq_refl) as [converted].
          exact (sq (conv_ctx_inst_ass _ _ binder sd (subst0 values A) a b _ _ _ converted walk)).
       -- intro walk. apply (proj2 sound).
          exact (conv_ctx_inst_prefix_unmove (conv_ctx_inst_ass_rest (conv_ctx_inst_cons_unmove walk))).
   + exists false. split.
     2: { split.
       - split; [discriminate|]. intro walk. apply (proj2 correct).
         exact (conv_ctx_inst_ass_component (conv_ctx_inst_cons_unmove walk)).
       - intro all_shortcuts. depelim all_shortcuts. apply shortcut_answer. assumption. }
     rw template_telescope_product_cons.
     cbn [mkProd_or_LetIn subst0 subst trans map].
     eapply template_backend_arguments_cons;
       [apply template_backend_whnf_product|exact exposedR|exact names|exact argument|constructor].
Qed.

Corollary template_split_declared_arguments_from_shared_order tel ownTel args args' n m
 (left : C.deep_args Σ Γ args tel n) (right : C.deep_args Σ Δ args' ownTel m)
 s T r U
 (localL : wf_local Σ (Γ ,,, List.rev tel))
 (localR : wf_local Σ (Δ ,,, List.rev ownTel))
 (common : ctx_inst (typing Σ) Γ args' tel)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ)
   (trans (it_mkProd_or_LetIn (List.rev tel) s T))
   (trans (it_mkProd_or_LetIn (List.rev ownTel) r U))
   (map trans args) (map trans args')) (Some answer) /\
   (answer = true <-> ∥ conv_ctx_inst conversion Γ args args' tel ∥) /\
   (All2 (fun a b => template_partial_shortcut (trans a) (trans b) = true) args args' -> answer = true).
Proof.
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 tel)) left)
   as [source same_size].
 assert (bound : csize source + csize right <= comparison_forest_size evidence.1).
 { now rw same_size. }
 destruct (template_split_declared_prefix_agreement tel [] [] [] args args' n m ownTel
   source right s T r U conv_subslet2_empty (sq localL) (ctx_inst_empty_move (sq common))
   (template_split_telescope_relevances_typed ownTel Δ localR) bound)
   as [answer [computed [sound shortcuts]]].
 exists answer. split.
 - now rw subst_empty in computed.
 - split; [|exact shortcuts]. split.
   + intro accepted. apply conv_ctx_inst_empty_move. exact (proj1 sound accepted).
   + intro walk. apply (proj2 sound). exact (conv_ctx_inst_empty_unmove walk).
Qed.
End PrefixWalk.
End TemplateConversionTwoContextsArgumentAgreement.

(** * [TemplateConversionTwoContextsNeutralAgreement] *)
Module TemplateConversionTwoContextsNeutralAgreement.
Arguments existT {A P}.
(** Neutral comparison accepts convertible heads and rejects absence of
    declarative head agreement. Its two contexts remain independent. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAlphaAdmissible.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICDeepNormal PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateSyntaxEquality TemplateConversionFoundations.TemplateConversionCase PCUICConversionCongruence PCUICCertifiedComparisonOrder PCUICSafeConversionView TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsProgress PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_split_neutral_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations)
 `{backend : template_split_backend declarations (template_universes Σ)} Γ Δ t u : Prop :=
 ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥ ->
 exists answer, graph (@template_split_body declarations (template_universes Σ) backend)
   (split_neutral (trans_local Γ) (trans_local Δ) (trans t) (trans u)) (Some answer) /\
   (answer = true -> template_heterogeneous_conversion Σ Γ t u) /\
   (answer = false -> ∥ declarative_neutral_agree Σ Γ t u ∥ -> False).

Lemma template_split_projection_shortcut_components p q c d
 (accepted : template_partial_shortcut (Ast.tProj p c) (Ast.tProj q d) = true) :
 p = q /\ template_partial_shortcut c d = true.
Proof.
 change ((if TemplateSyntaxEquality.eqb_template_term (Ast.tProj p c) (Ast.tProj q d) then true else
   if eqb p q then template_partial_shortcut c d else false) = true) in accepted.
 destruct (TemplateSyntaxEquality.eqb_template_term (Ast.tProj p c) (Ast.tProj q d)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   injection same as -> ->. split; [reflexivity|apply template_partial_shortcut_reflexive].
 - destruct (eqb p q) eqn:projections; [|discriminate accepted].
   split; [exact (ReflectEq.eqb_eq _ _ projections)|exact accepted].
Qed.

Definition template_split_atomic_neutral_tag (t : term) : option nat :=
 match t with tRel _ => Some 0 | tConst _ _ => Some 1 | tProj _ _ _ _ _ => Some 2 | _ => None end.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.

Theorem template_split_atomic_neutral_mismatch Γ Δ t u i j
 (left_tag : template_split_atomic_neutral_tag t = Some i)
 (right_tag : template_split_atomic_neutral_tag u = Some j)
 (different : i <> j) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 destruct t; try discriminate left_tag; destruct u; try discriminate right_tag.
 all: inversion left_tag; inversion right_tag; subst i j; try contradiction.
 all: intro contexts; exists false; split.
 all: try solve [apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend; constructor].
 all: split; [discriminate|]; intros no [agrees]; depelim agrees.
Qed.

Theorem template_split_relative_agreement Γ Δ i j :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (tRel i) (tRel j).
Proof.
 intro contexts. exists (Nat.eqb i j). split.
 - apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend.
   try template_split_unfold backend.
 change (orec_returns body (TemplateSplit.neutral_step declarations universes
     (trans_local Γ) (trans_local Δ) (Ast.tRel i) (Ast.tRel j)) (Some (Nat.eqb i j))).
   unfold TemplateSplit.neutral_step.
   cbn [template_partial_shortcut TemplateSyntaxEquality.eqb_template_term TemplateSyntaxEquality.template_physical_shortcut template_surface_step].
   destruct (eqb i j) eqn:same.
   + apply ReflectEq.eqb_eq in same. subst j. rw Nat.eqb_refl. constructor.
   + constructor.
 - split.
   + intro equal. apply Nat.eqb_eq in equal. subst j. intros A B left right.
     apply sq. apply conv_Refl. exact left.
   + intros distinct [agrees]. depelim agrees. rw Nat.eqb_refl in distinct. discriminate.
Qed.

Lemma template_split_constant_shortcut_same c u d v
 (accepted : template_partial_shortcut (Ast.tConst c u) (Ast.tConst d v) = true) :
 c = d /\ u = v.
Proof.
 unfold template_partial_shortcut in accepted.
 destruct (TemplateSyntaxEquality.eqb_template_term (Ast.tConst c u) (Ast.tConst d v)) eqn:same.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in same.
   injection same as -> ->. split; reflexivity.
 - cbn [template_surface_step] in accepted.
   destruct (eqb c d) eqn:names; [|discriminate accepted].
   split; [exact (ReflectEq.eqb_eq _ _ names)|exact (ReflectEq.eqb_eq _ _ accepted)].
Qed.

Theorem template_split_constant_agreement Γ Δ c u d v :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (tConst c u) (tConst d v).
Proof.
 intro contexts.
 destruct (template_partial_shortcut (Ast.tConst c u) (Ast.tConst d v)) eqn:shortcut.
 - destruct (template_split_constant_shortcut_same _ _ _ _ shortcut) as [-> ->].
   exists true. split; [apply template_split_neutral_shortcut; exact shortcut|].
   split; [intro yes|discriminate]. intros A B left right.
   apply sq. apply conv_Refl. exact left.
 - destruct (eqb c d) eqn:names.
   + apply ReflectEq.eqb_eq in names. subst d.
     exists (normal_form_eqb Σ (normal_instance u) (normal_instance v)). split.
     * apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend.
       try template_split_unfold backend.
 change (orec_returns body (TemplateSplit.neutral_step declarations universes
         (trans_local Γ) (trans_local Δ) (Ast.tConst c u) (Ast.tConst c v))
         (Some (normal_form_eqb Σ (normal_instance u) (normal_instance v)))).
       unfold TemplateSplit.neutral_step. rw shortcut ReflectEq.eqb_refl template_universes_instance_eqb.
       constructor.
     * split.
       -- intro same. apply normal_instance_eqb_spec in same. intros A B left right.
          destruct (inversion_tConst (wfΣ := wfΣ) left) as [decl [local [declared consistent]]].
          destruct (const_node_data (sq wfΣ) declared (sq right)) as [[_ consistent']].
          apply sq. eapply (conversion_retype wfΣ); [|exact left].
          eapply conv_Const; [exact local|exact declared|exact consistent|exact consistent'|exact same].
       -- intros no [agrees]. depelim agrees.
          assert (yes : normal_form_eqb Σ (normal_instance u) (normal_instance v) = true).
          { apply normal_instance_eqb_spec. assumption. }
          rw yes in no. discriminate.
   + exists false. split.
     * apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend.
       try template_split_unfold backend.
 change (orec_returns body (TemplateSplit.neutral_step declarations universes
         (trans_local Γ) (trans_local Δ) (Ast.tConst c u) (Ast.tConst d v)) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut names. constructor.
     * split; [discriminate|]. intros no [agrees]. depelim agrees.
       rw ReflectEq.eqb_refl in names. discriminate.
Qed.

Theorem template_split_projection_agreement Γ Δ p q inst inst' pars pars' s r c d
 (continued : template_split_neutral_agreement (Σ := Σ) declarations Γ Δ c d) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (tProj p inst pars s c) (tProj q inst' pars' r d).
Proof.
 intro contexts.
 destruct (template_partial_shortcut (Ast.tProj p (trans c)) (Ast.tProj q (trans d))) eqn:shortcut.
 - destruct (template_split_projection_shortcut_components _ _ _ _ shortcut) as [-> scrutinees].
   destruct (continued contexts) as [answer [computed [positive negative]]].
   pose proof (accepted := template_split_neutral_shortcut declarations universes
     (trans_local Γ) (trans_local Δ) _ _ scrutinees).
   pose proof (same := graph_functional body (split_neutral _ _ _ _) _ _ computed accepted).
   injection same as ->. exists true. split.
   + apply template_split_neutral_shortcut. exact shortcut.
   + split; [intro yes|discriminate].
     exact (template_projection_heterogeneous_conversion wfΣ hInj hNorm (positive eq_refl)).
 - destruct (eqb p q) eqn:projections.
   + apply ReflectEq.eqb_eq in projections. subst q.
     destruct (continued contexts) as [answer [computed [positive negative]]].
     exists answer. split.
     * apply template_backend_projection; [exact shortcut|apply ReflectEq.eqb_refl|exact computed].
     * split.
       -- intro yes. exact (template_projection_heterogeneous_conversion wfΣ hInj hNorm (positive yes)).
       -- intros no [agrees]. apply (negative no). apply sq.
          exact (declarative_neutral_proj_head_agreement agrees).
   + exists false. split.
     * apply (orec_returns_graph body (split_neutral _ _ _ _)); try template_split_unfold backend.
       try template_split_unfold backend.
 change (orec_returns body (TemplateSplit.neutral_step declarations universes
         (trans_local Γ) (trans_local Δ) (Ast.tProj p (trans c)) (Ast.tProj q (trans d))) (Some false)).
       unfold TemplateSplit.neutral_step. rw shortcut projections. constructor.
     * split; [discriminate|]. intros no [agrees]. depelim agrees.
       rw ReflectEq.eqb_refl in projections. discriminate.
Qed.

Theorem template_split_retained_projection_agreement Γ Δ p q inst inst' pars pars' s r c d evidence
 (represented : template_partial_represents (Σ := Σ)
   (partial_neutral_between Γ Δ (tProj p inst pars s c) (tProj q inst' pars' r d)) evidence)
 (earlier : forall Ξ Ω t u residual,
   template_partial_represents (Σ := Σ) (partial_neutral_between Ξ Ω t u) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_neutral_agreement (Σ := Σ) declarations Ξ Ω t u) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ
   (tProj p inst pars s c) (tProj q inst' pars' r d).
Proof.
 apply template_split_projection_agreement.
 assert (supported : ∥ {forest & template_partial_neutral_between_represents (Σ := Σ) Γ Δ
   (tProj p inst pars s c) (tProj q inst' pars' r d) forest} ∥).
 { apply sq. exists evidence.1. exact (proj1 represented). }
 destruct (template_partial_neutral_between_projection_lower Γ Δ p inst pars s c q inst' pars' r d supported)
   as [_ select].
 destruct (select evidence represented) as [residual [selected smaller]].
 exact (earlier Γ Δ c d residual selected smaller).
Qed.
End Agreement.
End TemplateConversionTwoContextsNeutralAgreement.

(** * [TemplateConversionTwoContextsSpines] *)
Module TemplateConversionTwoContextsSpines.
Arguments existT {A P}.
(** Application spines retain the products exposed by their own principal
    types, the next argument, and the remaining dependent spine. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAlphaAdmissible.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionAgreements.TemplateConversionPositive TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Views.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).
Record template_split_spine_view {Γ h T a args n R}
 (parent : C.deep_spine Σ Γ h T (a :: args) n R) := {
 spine_name : aname;
 spine_domain_sort : sort;
 spine_codomain_sort : sort;
 spine_domain : term;
 spine_codomain : term;
 spine_type_sort : sort;
 spine_domain_form : normal_form;
 spine_argument_form : normal_form;
 spine_rest_form : normal_form;
 spine_type_sorted : typing Σ Γ T (tSort spine_type_sort);
 spine_red : C.whred Σ Γ T
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain);
 spine_stop : C.whnf Σ Γ
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain);
 spine_relevance : Sort.is_sprop (template_relevance_sort spine_name.(binder_relevance)) =
   Sort.is_sprop spine_domain_sort;
 spine_argument : C.deep_normal Σ Γ a.(aa_arg) spine_argument_form
   spine_domain spine_domain_form spine_domain_sort;
 spine_rest : C.deep_spine Σ Γ (mkApp a h) (subst0 [a.(aa_arg)] spine_codomain)
   args spine_rest_form R;
 spine_smaller : csize spine_red + csize spine_stop + csize spine_argument + csize spine_rest < csize parent;
 spine_product_sorted : typing Σ Γ
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain) (tSort spine_type_sort);
 spine_head_exposed : typing Σ Γ h
   (tProd spine_name spine_domain_sort spine_codomain_sort spine_domain spine_codomain);
 spine_applied : typing Σ Γ (mkApp a h) (subst0 [a.(aa_arg)] spine_codomain)
}.

Lemma template_split_spine_view_of (wfΣ : wf Σ) Γ h T a args n R
 (parent : C.deep_spine Σ Γ h T (a :: args) n R) : template_split_spine_view parent.
Proof.
 depelim parent. depelim parent4.
 refine {| spine_name := na'; spine_domain_sort := sA'; spine_codomain_sort := sB';
   spine_domain := A'; spine_codomain := B'; spine_type_sort := sT;
   spine_domain_form := nA'; spine_argument_form := narg'; spine_rest_form := nargs;
   spine_red := parent4_1; spine_stop := parent4_2;
   spine_argument := parent6; spine_rest := parent7 |}.
 - assumption.
 - exact (template_binder_relevance_sort
     (inversion_tProd (conv_typing wfΣ _  _ _ _ c).2).1).
 - change (csize parent4_1 + csize parent4_2 + csize parent6 + csize parent7 <
     S (csize parent1 + csize parent2 + csize parent3 +
       S (csize parent4_1 + csize parent4_2) + csize parent5 + csize parent6 + csize parent7 + csize parent8)). lia. - exact (conv_typing wfΣ _  _ _ _ c).2.
 - eapply type_Conv; [exact t|exact (conv_typing wfΣ _  _ _ _ c).2|exact c].
 - assumption.
Qed.
End Views.

Section Arguments.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (Γ Δ : context) (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).

Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall a b D E sa sb nD nE nx ny
 (left : C.deep_normal Σ Γ a nx D nD sa) (right : C.deep_normal Σ Δ b ny E nE sb),
 csize left + csize right < comparison_forest_size evidence.1 ->
 exists answer, graph body
   (split_compare (trans_local Γ) (trans D) sa (trans_local Δ) (trans E) sb (trans a) (trans b)) (Some answer).
End Arguments.
End TemplateConversionTwoContextsSpines.

(** * [TemplateConversionTwoContextsSpineAgreement] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonSteps.
Module TemplateConversionTwoContextsSpineAgreement.
Arguments existT {A P}.
(** Accepted spine prefixes justify the common typing of the next argument.
    Reduction and recursive calls retain the original certificates and contexts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedSpine PCUICAlphaAdmissible.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComparisonSteps.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionSimulations.TemplateConversionSpine TemplateConversionAgreements.TemplateConversionPositive PCUICSafeConversionView PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsSpines TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsGlobalHeads TemplateConversionTwoContextsProgress TemplateSyntaxEquality PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ).

Lemma template_split_conversion_heterogeneous Γ t u A
 (converted : ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥) :
 template_heterogeneous_conversion Σ Γ t u.
Proof.
 intros B D left right. destruct converted as [converted]. apply sq.
 exact (conversion_retype wfΣ converted left).
Qed.

Lemma template_split_spine_argument_common Γ Δ h k na sa sb D E nb sc sd F G sT sU b
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
 (heads : template_heterogeneous_conversion Σ Γ h k)
 (left : Σ ⨾ Γ ⊢ h : tProd na sa sb D E)
 (right : Σ ⨾ Δ ⊢ k : tProd nb sc sd F G)
 (sorted_left : Σ ⨾ Γ ⊢ tProd na sa sb D E : tSort sT)
 (sorted_right : Σ ⨾ Δ ⊢ tProd nb sc sd F G : tSort sU)
 (domain : Σ ⨾ Γ ⊢ D : tSort sa) (argument : Σ ⨾ Δ ⊢ b : F) :
 eq_binder_annot na nb /\ ∥ Σ ⨾ Γ ⊢ b : D ∥.
Proof.
 destruct contexts as [contexts].
 pose proof (right_common := EC.ctx_moves_typing wfΣ contexts right).
 pose proof (sorted_common := EC.ctx_moves_typing wfΣ contexts sorted_right).
 pose proof (argument_common := EC.ctx_moves_typing wfΣ contexts argument).
 destruct (heads _ _ left right_common) as [converted].
 pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ (conv_typing wfΣ _  _ _ _ converted).2 right_common).
 destruct (EC.chain_products_domains wfΣ hNorm hInj sorted_left sorted_common ch) as [names [_ domains]].
 split; [exact names|]. apply sq.
 exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym domains) argument_common).
Qed.
End Typing.

Definition template_split_spine_arguments_agree {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 Γ (args bs : list app_annot) : Prop :=
 ∥ All2 (fun a b => template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) args bs ∥.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).
Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_spine_arguments_agreement (args : list app_annot) :
 forall h T n R (left : C.deep_spine Σ Γ h T args n R)
 k U bs m S (right : C.deep_spine Σ Δ k U bs m S),
 template_heterogeneous_conversion Σ Γ h k ->
 csize left + csize right <= comparison_forest_size evidence.1 ->
 exists answer, exec (TemplateSplit.arguments (trans_local Γ) (trans_local Δ) (trans T) (trans U)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) bs)) (Some answer) /\
   (answer = true <-> template_split_spine_arguments_agree (Σ := Σ) Γ args bs) /\
   (All2 (fun a b => template_partial_shortcut (trans a.(aa_arg)) (trans b.(aa_arg)) = true) args bs ->
     answer = true).
Proof.
 induction args as [|a args ih]; intros h T n R left k U bs m S right heads bounded;
   destruct bs as [|b bs].
 - exists true. split; [constructor|]. split; [|reflexivity].
   split; [intro; apply sq; constructor|reflexivity].
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - exists false. split; [constructor|]. split.
   + split; [discriminate|intros [impossible]; depelim impossible].
   + intro impossible; depelim impossible.
 - destruct (template_split_spine_view_of wfΣ _ _ _ _ _ _ _ left)
     as [na sa sb D E sT nD nx nxs sortedL redL stopL relevanceL argL restL smallerL productL headL appliedL].
   destruct (template_split_spine_view_of wfΣ _ _ _ _ _ _ _ right)
     as [nb sc sd F G sU nF ny nys sortedR redR stopR relevanceR argR restR smallerR productR headR appliedR].
   pose (queryL := ({| head_task_end := tProd na sa sb D E;
     head_task_red := redL; head_task_stop := stopL |} : template_head_task (Σ := Σ) Γ T)).
   pose (queryR := ({| head_task_end := tProd nb sc sd F G;
     head_task_red := redR; head_task_stop := stopR |} : template_head_task (Σ := Σ) Δ U)).
   assert (lowerL : template_partial_evidence_lt
     (template_task_forest (task_head Γ T queryL), template_task_syntax (task_head Γ T queryL)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redL + csize stopL < comparison_forest_size evidence.1). lia. }
   assert (lowerR : template_partial_evidence_lt
     (template_task_forest (task_head Δ U queryR), template_task_syntax (task_head Δ U queryR)) evidence).
   { left. cbn [fst]. rw template_task_forest_size.
     change (csize redR + csize stopR < comparison_forest_size evidence.1). lia. }
   pose proof (exposedL := earlier_heads Γ T queryL lowerL sT sortedL).
   pose proof (exposedR := earlier_heads Δ U queryR lowerR sU sortedR).
   pose proof (typedL := C.deep_normal_soundness Σ _ _ _ _ _ _ argL).
   pose proof (typedR := C.deep_normal_soundness Σ _ _ _ _ _ _ argR).
   pose proof (domain := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argL)).
   destruct (template_split_spine_argument_common wfΣ hInj hNorm Γ Δ h k na sa sb D E nb sc sd F G sT sU
     b.(aa_arg) contexts heads headL headR productL productR domain typedR) as [names common].
   assert (namesb : eqb na.(binder_relevance) nb.(binder_relevance) = true).
   { change (na.(binder_relevance) = nb.(binder_relevance)) in names. rw names. apply ReflectEq.eqb_refl. }
   assert (argument_lower : csize argL + csize argR < comparison_forest_size evidence.1) by lia.
   destruct (template_split_retained_argument_agreement declarations evidence earlier_values
     Γ Δ a.(aa_arg) b.(aa_arg) D F sa sc nD nF nx ny argL argR contexts common
     (template_split_origin_sorts wfΣ hInj hNorm contexts common typedR domain
       (C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ argR)))
     argument_lower)
     as [answer [compared correct]].
   assert (argument : graph body
     (split_compare (trans_local Γ) (trans D) (template_relevance_sort na.(binder_relevance))
       (trans_local Δ) (trans F) (template_relevance_sort nb.(binder_relevance))
       (trans a.(aa_arg)) (trans b.(aa_arg))) (Some answer)).
   { eapply template_split_compare_relevance; [symmetry; exact relevanceL|symmetry; exact relevanceR|exact compared]. }
   assert (argument_iff : answer = true <-> template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)).
   { split.
     - intro yes. apply (template_split_conversion_heterogeneous wfΣ _ _ _ D). now apply correct.
     - intro related. apply correct. destruct common as [common]. exact (related _ _ typedL common). }
   destruct answer.
   + pose proof (argument_converted := proj1 argument_iff eq_refl).
     pose proof (applied := template_application_heterogeneous_conversion wfΣ hInj hNorm heads argument_converted).
     assert (rest_bound : csize restL + csize restR <= comparison_forest_size evidence.1) by lia.
     destruct (ih _ _ _ _ restL _ _ _ _ _ restR applied rest_bound) as [last [continued [agrees shortcuts]]].
     exists last. split.
     * cbn [map]. eapply template_backend_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|].
       rw -(trans_subst E [a.(aa_arg)] 0) -(trans_subst G [b.(aa_arg)] 0). exact continued.
     * split.
       -- rw agrees. split.
          ++ intros [tail]. apply sq. constructor; assumption.
          ++ intros [all]. depelim all. exact (sq all).
       -- intro all. depelim all. apply shortcuts. assumption.
   + exists false. split.
     * cbn [map]. eapply template_backend_arguments_cons;
         [exact exposedL|exact exposedR|exact namesb|exact argument|constructor].
     * split.
       -- split; [discriminate|]. intros [all]. depelim all.
          apply (proj2 argument_iff). assumption.
       -- intro all. depelim all.
          eapply template_split_shortcut_answer; [exact compared|assumption].
Qed.
End Agreement.

Lemma template_split_stopped_application_shortcut h g xs ys
 (left : template_surface_step (Ast.tApp h xs) = None)
 (right : template_surface_step (Ast.tApp g ys) = None)
 (accepted : template_partial_shortcut (Ast.tApp h xs) (Ast.tApp g ys) = true) :
 (template_partial_shortcut h g = true) *
   All2 (fun a b => template_partial_shortcut a b = true) xs ys.
Proof.
 unfold template_partial_shortcut at 1 in accepted. fold template_partial_shortcut in accepted.
 rw left right in accepted.
 destruct (TemplateSyntaxEquality.eqb_template_term (Ast.tApp h xs) (Ast.tApp g ys)) eqn:identical.
 - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
   injection identical as -> ->. split; [apply template_partial_shortcut_reflexive|].
   clear left right accepted. induction ys as [|y ys ih]; [constructor|].
   constructor; [apply template_partial_shortcut_reflexive|exact ih].
 - destruct (template_partial_shortcut h g) eqn:heads; [|discriminate accepted].
   split; [reflexivity|]. apply template_split_shortcut_list. exact accepted.
Qed.

Lemma template_split_application_heads_false declarations universes
 `{backend : template_split_backend declarations universes} Γ Δ h g xs ys
 (shortcut : template_partial_shortcut (Ast.tApp h xs) (Ast.tApp g ys) = false)
 (heads : graph (@template_split_body declarations universes backend) (split_neutral Γ Δ h g) (Some false)) :
 graph (@template_split_body declarations universes backend)
   (split_neutral Γ Δ (Ast.tApp h xs) (Ast.tApp g ys)) (Some false).
Proof.
 apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
 try template_split_unfold backend.
 change (orec_returns (@template_split_body declarations universes backend)
   (TemplateSplit.neutral_step declarations universes Γ Δ (Ast.tApp h xs) (Ast.tApp g ys)) (Some false)).
 unfold TemplateSplit.neutral_step. rw shortcut.
 apply template_backend_and_false. apply template_backend_neutral. exact heads.
Qed.

Lemma template_split_spine_declarative_components {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) Γ h k args bs (left : isApp h = false) (right : isApp k = false)
 (agreement : ∥ declarative_neutral_agree Σ Γ (mkApps h args) (mkApps k bs) ∥) :
 ∥ declarative_neutral_agree Σ Γ h k ∥ /\ template_split_spine_arguments_agree (Σ := Σ) Γ args bs.
Proof.
 destruct agreement as [agreement].
 pose proof (decomposed := declarative_agreement_decompose_app_rec agreement [] [] All2_nil).
 change (declarative_neutral_agree Σ Γ (decompose_app (mkApps h args)).1
   (decompose_app (mkApps k bs)).1 *
   All2 (spine_entry_declarative_agreement Σ Γ) (decompose_app (mkApps h args)).2
     (decompose_app (mkApps k bs)).2) in decomposed.
 rw (decompose_app_mkApps h args ltac:(now rw left))
   (decompose_app_mkApps k bs ltac:(now rw right)) in decomposed.
 split; [exact (sq decomposed.1)|]. apply sq.
 eapply All2_impl; [exact decomposed.2|]. intros a b related.
 destruct related.2.2.2.2.2 as [A converted].
 exact (template_split_conversion_heterogeneous wfΣ _ _ _ A (sq converted)).
Qed.

Section Applications.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (Γ Δ : context)
 (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) (evidence : template_partial_evidence (Σ := Σ)).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Variable earlier_heads : forall Ξ T (query : template_head_task (Σ := Σ) Ξ T),
 template_partial_evidence_lt
   (template_task_forest (task_head Ξ T query), template_task_syntax (task_head Ξ T query)) evidence ->
 forall s, typing Σ Ξ T (tSort s) ->
 graph body (split_local (request_whnf (trans_local Ξ) (trans T))) (Some (trans query.(head_task_end))).
Variable earlier_values : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child.

Theorem template_split_spine_application_agreement h T args n R
 (left : C.deep_spine Σ Γ h T args n R) k U bs m S
 (right : C.deep_spine Σ Δ k U bs m S)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1)
 (left_head : isApp h = false) (right_head : isApp k = false)
 (left_prefix : template_origin_prefix h = []) (right_prefix : template_origin_prefix k = [])
 (left_nonempty : args <> []) (right_nonempty : bs <> [])
 (left_stopped : template_surface_step (trans (mkApps h args)) = None)
 (right_stopped : template_surface_step (trans (mkApps k bs)) = None)
 (heads : template_split_neutral_agreement (Σ := Σ) declarations Γ Δ h k)
 (inferredL : graph body (split_local (request_infer (trans_local Γ) (trans h))) (Some (trans T)))
 (inferredR : graph body (split_local (request_infer (trans_local Δ) (trans k))) (Some (trans U))) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ (mkApps h args) (mkApps k bs).
Proof.
 intro related.
 pose proof (erasedL := template_trans_application_spine h args left_head left_prefix left_nonempty).
 pose proof (erasedR := template_trans_application_spine k bs right_head right_prefix right_nonempty).
 rw erasedL in left_stopped. rw erasedR in right_stopped.
 destruct (heads related) as [answer [compared [positive negative]]].
 destruct answer.
 - pose proof (head_conversion := positive eq_refl).
   destruct (template_split_spine_arguments_agreement wfΣ hInj hNorm declarations Γ Δ contexts evidence
     earlier_heads earlier_values args h T n R left k U bs m S right head_conversion bounded)
     as [answer [arguments [correct shortcuts]]].
   exists answer. split.
   + rw erasedL erasedR.
     destruct (template_partial_shortcut (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
       (Ast.tApp (trans k) (map (fun b => trans b.(aa_arg)) bs))) eqn:shortcut.
     * destruct (template_split_stopped_application_shortcut _ _ _ _ left_stopped right_stopped shortcut)
         as [_ argument_shortcuts].
       pose proof (yes := shortcuts (All2_map_inv argument_shortcuts)). subst answer.
       apply template_split_neutral_shortcut. exact shortcut.
     * eapply template_backend_application; eassumption.
   + split.
     * intro yes. destruct (proj1 correct yes) as [arguments_converted].
       exact (template_mkApps_heterogeneous_conversion wfΣ hInj hNorm head_conversion arguments_converted).
     * intros no agreed.
       destruct (template_split_spine_declarative_components wfΣ Γ h k args bs left_head right_head agreed)
         as [_ args_agree].
       pose proof (yes := proj2 correct args_agree). congruence.
 - exists false. split.
   + rw erasedL erasedR. apply template_split_application_heads_false; [|exact compared].
     destruct (template_partial_shortcut (Ast.tApp (trans h) (map (fun a => trans a.(aa_arg)) args))
       (Ast.tApp (trans k) (map (fun b => trans b.(aa_arg)) bs))) eqn:shortcut; [|reflexivity].
     destruct (template_split_stopped_application_shortcut _ _ _ _ left_stopped right_stopped shortcut)
       as [head_shortcut _].
     pose proof (accepted := template_split_neutral_shortcut declarations (template_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans h) (trans k) head_shortcut).
     discriminate (graph_functional body _ _ _ compared accepted).
   + split; [discriminate|]. intros no agreed.
     apply (negative eq_refl).
     exact (proj1 (template_split_spine_declarative_components wfΣ Γ h k args bs left_head right_head agreed)).
Qed.
End Applications.
End TemplateConversionTwoContextsSpineAgreement.

(** * [TemplateConversionTwoContextsApplications] *)
Module TemplateConversionTwoContextsApplications.
Arguments existT {A P}.
(** Ordinary applications compare the retained head and the argument at its
    inferred domain. Each operand keeps its own reader and type exposure. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionComparisonRanks.TemplateConversionApplicationProgress TemplateConversionSimulations.TemplateConversionSpine TemplateConversionAgreements.TemplateConversionPositive TemplateSyntaxEquality TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICSafeConversionView PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsReader TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsSpineAgreement TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutral PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_split_application_head (f : term) : bool :=
 match f with tRel _ | tConst _ _ | tProj _ _ _ _ _ | tCase _ _ _ _ => true | _ => false end.

Section Retained.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).
Definition template_split_retained_application_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ t _ _ _ => fun cert => forall na sa sb A B f a,
     t = tApp na sa sb A B f a -> PCUICNormalSyntax.isFixApp f = false ->
     ∑ view : template_application_certificates (Σ := Σ) Γ f a,
       csize view.(app_certificate_head) + csize view.(app_certificate_argument) < csize cert
 | _ => fun _ => unit end cert.

Lemma template_split_retained_application j (cert : C.certified_derivation Σ j) :
 template_split_retained_application_statement j cert.
Proof.
 induction cert; cbn [template_split_retained_application_statement] in *; try exact tt.
 all: intros na0 sa0 sb0 dom cod f0 arg0 same ordinary; try discriminate same.
 1: { noconf same.
   pose (view := ({| app_certificate_head := cert2;
     app_certificate_argument := cert7; app_certificate_product := cert6 |} :
     template_application_certificates (Σ := Σ) Γ f a)).
   exists view. change (csize cert2 + csize cert7 <
     Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
 1: { exfalso. pose proof (f_equal head same) as heads.
   change (head (mkApps (tFix mfix idx) args) =
     head (mkApp (mk_app_annot na0 sa0 sb0 dom cod arg0) f0)) in heads.
   rw head_mkApps head_tapp in heads. unfold PCUICNormalSyntax.isFixApp in ordinary. rw -heads in ordinary. discriminate. }
 all: try match goal with
   | IH : forall na sa sb A B f a, _ = tApp na sa sb A B f a -> _ -> ∑ _ : _, _ |- _ =>
       destruct (IH na0 sa0 sb0 dom cod f0 arg0 same ordinary) as [view smaller];
       exists view; cbn [certified_derivation_size]; lia
   end.
 1: { pose proof (r := IHcert na0 sa0 sb0 dom cod f0 arg0 same ordinary);
   destruct r as [view smaller]; exists view.
   enough (csize cert < csize (C.dn_neutral_lower Σ Γ t n s s' i u args cert t0 w l)) by lia.
   change (csize cert < Datatypes.S (csize cert)); lia. }
 1: { pose proof (r := IHcert1 na0 sa0 sb0 dom cod f0 arg0 same ordinary);
   destruct r as [view smaller]; exists view.
   enough (csize cert1 < csize (C.dn_neutral_red Σ Γ t A A' s n cert1 cert2 t0)) by lia.
   change (csize cert1 < Datatypes.S (csize cert1 + csize cert2)); lia. }
Qed.
End Retained.

Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : template_environment_view Σ declarations).
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Let body := @template_split_body declarations (template_universes Σ) backend.
Local Abbreviation csize c := (certified_derivation_size _ c).

End Agreement.
End TemplateConversionTwoContextsApplications.

(** * [TemplateConversionTwoContextsNeutralMismatch] *)
Module TemplateConversionTwoContextsNeutralMismatch.
Arguments existT {A P}.
(** Different supported neutral shapes reject without inspecting children. *)
Import utils.
Import config BasicAst Universes Reflect.
Import PCUICAst PCUICTyping.
Import PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionTwoContextsNeutralAgreement PartialFixpoint.
Import Partial PFix.
Import Equations.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_split_neutral_tag (t : term) : option nat :=
 match t with
 | tRel _ => Some 0 | tConst _ _ => Some 1 | tApp _ _ _ _ _ _ _ => Some 2
 | tCase _ _ _ _ => Some 3 | tProj _ _ _ _ _ => Some 4
 | tFix _ _ => Some 5 | tCoFix _ _ => Some 6 | tPrim _ => Some 7 | _ => None
 end.
Definition template_split_neutral_shape_mismatch (t u : term) : bool :=
 match template_split_neutral_tag t, template_split_neutral_tag u with
 | Some i, Some j => negb (Nat.eqb i j) | _, _ => false
 end.

Definition template_split_neutral_metadata_mismatch (t u : term) : bool :=
 match t, u with
 | tCase ci _ _ _, tCase cj _ _ _ => negb (eqb ci cj)
 | tFix _ i, tFix _ j | tCoFix _ i, tCoFix _ j => negb (Nat.eqb i j)
 | _, _ => template_split_neutral_shape_mismatch t u
 end.

Lemma template_split_neutral_metadata_agreement {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} Γ t u
 (agreement : declarative_neutral_agree Σ Γ t u) :
 template_split_neutral_metadata_mismatch t u = false.
Proof.
 destruct agreement; cbn [template_split_neutral_metadata_mismatch];
   try reflexivity; now rw ?ReflectEq.eqb_refl ?Nat.eqb_refl.
Qed.

Theorem template_split_neutral_metadata_rejection {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 declarations
 `{backend : template_split_backend declarations (template_universes Σ)} Γ Δ t u
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (mismatch : template_split_neutral_metadata_mismatch t u = true) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 intro contexts. exists false. split.
 - apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
   try template_split_unfold backend.
 change (orec_returns (@template_split_body declarations (template_universes Σ) backend)
     (TemplateSplit.neutral_step declarations (template_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans t) (trans u)) (Some false)).
   unfold TemplateSplit.neutral_step. rw shortcut.
   destruct t; destruct u; try discriminate mismatch;
   cbn [trans];
   repeat match goal with
   | |- context [trans_prim trans ?q] => is_var q; destruct q as [? []]
   end;
   cbn [trans_prim projT1 projT2];
   repeat match goal with
   | |- context [Ast.mkApps (trans ?f) [_]] => destruct (trans f)
   end;
   try (apply Bool.negb_true_iff in mismatch; rw mismatch); constructor.
 - split; [discriminate|]. intros rejected [agreement].
   pose proof (same := template_split_neutral_metadata_agreement _ _ _ agreement).
   rw mismatch in same. discriminate.
Qed.
End TemplateConversionTwoContextsNeutralMismatch.

(** * [TemplateConversionTwoContextsAppliedMismatch] *)
Module TemplateConversionTwoContextsAppliedMismatch.
Arguments existT {A P}.
(** Different opaque heads reject an entire flattened application before
    either head's type or its arguments need to be read. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations.TemplateConversionSpine TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralMismatch TemplateConversionTwoContextsSpineAgreement PartialFixpoint.
Import Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_split_opaque_spine_head (t : term) : bool :=
 match t with
 | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ | tCoFix _ _ => true
 | _ => false end.

Lemma template_split_opaque_spine_head_shape h (head : template_split_opaque_spine_head h = true) :
 isApp h = false /\ template_origin_prefix h = [].
Proof. destruct h; try discriminate head; split; reflexivity. Qed.

Definition template_split_applied_head_mismatch (t u : term) : bool :=
 match decompose_app t, decompose_app u with
 | (h,_ :: _),(k,_ :: _) =>
   template_split_opaque_spine_head h && template_split_opaque_spine_head k &&
   negb (template_partial_shortcut (trans h) (trans k)) &&
   template_split_neutral_metadata_mismatch h k
 | _,_ => false end.

Theorem template_split_applied_head_rejection {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) declarations
 `{backend : template_split_backend declarations (template_universes Σ)} Γ Δ t u
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (mismatch : template_split_applied_head_mismatch t u = true) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 unfold template_split_applied_head_mismatch in mismatch.
 destruct (decompose_app t) as [h args] eqn:left_shape.
 destruct (decompose_app u) as [k bs] eqn:right_shape.
 destruct args as [|a args]; try discriminate mismatch; destruct bs as [|b bs]; try discriminate mismatch.
 apply Bool.andb_true_iff in mismatch as [prefix different].
 apply Bool.andb_true_iff in prefix as [heads head_shortcut].
 apply Bool.andb_true_iff in heads as [headL headR].
 apply Bool.negb_true_iff in head_shortcut.
 destruct (template_split_opaque_spine_head_shape h headL) as [flatL prefixL].
 destruct (template_split_opaque_spine_head_shape k headR) as [flatR prefixR].
 pose proof (decompose_app_inv left_shape) as left_source.
 pose proof (decompose_app_inv right_shape) as right_source.
 rw left_source right_source in shortcut |- *.
 intro contexts.
 assert (computed : graph (@template_split_body declarations (template_universes Σ) backend)
   (split_neutral (trans_local Γ) (trans_local Δ) (trans h) (trans k)) (Some false)).
 { apply (orec_returns_graph _ (split_neutral _ _ _ _)); try template_split_unfold backend.
   try template_split_unfold backend.
 change (orec_returns (@template_split_body declarations (template_universes Σ) backend)
     (TemplateSplit.neutral_step declarations (template_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans h) (trans k)) (Some false)).
   unfold TemplateSplit.neutral_step. rw head_shortcut.
   destruct h; try discriminate headL; destruct k; try discriminate headR;
     try discriminate different; cbn [trans];
     try (apply Bool.negb_true_iff in different; rw different); constructor. }
 exists false. split.
 - rw (template_trans_application_spine h (a :: args) flatL prefixL ltac:(discriminate))
     (template_trans_application_spine k (b :: bs) flatR prefixR ltac:(discriminate)) in shortcut |- *.
   exact (template_split_application_heads_false _ _ _ _ _ _ _ _ shortcut computed).
 - split; [discriminate|]. intros no agreement.
   destruct (proj1 (template_split_spine_declarative_components wfΣ Γ h k _ _ flatL flatR agreement))
     as [heads_agree].
   pose proof (same := template_split_neutral_metadata_agreement _ _ _ heads_agree).
   rw different in same. discriminate.
Qed.
End TemplateConversionTwoContextsAppliedMismatch.

(** * [TemplateConversionTwoContextsBlocks] *)
Module TemplateConversionTwoContextsBlocks.
Arguments existT {A P}.
(** Recursive blocks compare declarations before bodies. Both passes select
    the original certificates; bodies keep their full recursive context even
    as the list of definitions being compared gets shorter. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCases.
Import PCUICNormalCertificate.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionAgreements.TemplateConversionPositive TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartial TemplateConversionPartialProofs.TemplateConversionPartialOrder PCUICCertifiedComparisonOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsNeutral PartialFixpoint.
Import Util Partial PFix.
Import Equations.
Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Module B := TemplateBasicAst.

Section RecursiveHeads.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
End RecursiveHeads.

Section Blocks.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{backend : template_split_backend declarations universes}.
Let body := @template_split_body declarations universes backend.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation exec := (orec_returns body).
End Blocks.
End TemplateConversionTwoContextsBlocks.

Export TemplateConversionShortcutSoundness TemplateConversionShortcutStructure TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsProgress TemplateConversionTwoContextsGlobalHeads TemplateConversionPartialSoundness TemplateConversionTwoContextsReader TemplateConversionTwoContextsRelevance TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsDeclaredArguments TemplateConversionTwoContextsFunctions TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsSpines TemplateConversionTwoContextsSpineAgreement TemplateConversionTwoContextsApplications TemplateConversionTwoContextsNeutralMismatch TemplateConversionTwoContextsAppliedMismatch TemplateConversionTwoContextsBlocks.
