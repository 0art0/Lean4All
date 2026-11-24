(** * Soundness of the weak head step under an oracle: assembly

    docs/nat-whnf-rule.md, section 9. [whnf_step_oracle_sound_modulo] proves
    the statement [whnf_step_oracle_sound_statement] from four premises that
    are NOT proved: the unfolding of a fixpoint at a constructor
    ([fix_heads_sound]), the two quotient rules ([quot_heads_sound]), the
    projection step ([proj_step_sound]) and the case step
    ([case_step_sound]). The variable, constant, let, literal and
    application cases, with beta under lifts, are proved. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses
  PCUICTelescopeWf.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms PCUICComputationalNormalComparison.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionSimulations TemplateConversionSplitNeutrals TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionFoundations.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRelevance
  UntypedConversionSoundness UntypedRecordSoundness UntypedNeutralSoundness UntypedCaseSoundness
  UntypedSpineNormal.
From Partial Require Import Util Partial PFix.
From MetaRocq.SafeChecker Require TemplateConversionSplitTypes TemplateConversionVerdicts.
From MetaRocq.PCUIC Require PCUICConversionChain PCUICChainCollapse PCUICAnnotatedTypingUnique.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICProductChains.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICQuotReductRetyping PCUICErasureNormalDeterminism.
From MetaRocq.PCUIC Require PCUICLiftTower.
Import TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSyntactic.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement.

(** * Soundness of a weak head answer under an oracle: applications

    docs/nat-whnf-rule.md, section 9.3. The head atom of a Template spine is
    replaced by the oracle's answer through the application nodes and the
    lifts of its source ([spine_head]); a lambda at the head of the answer
    contracts with the first argument ([beta_spine]). *)
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfAtoms.
From MetaRocq.PCUIC.Conversion Require PCUICErasureNormalDeterminism.
From MetaRocq.UntypedSafeChecker Require UntypedConversionStepSoundness.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfApp.

From MetaRocq.SafeChecker Require Import TemplateConversionDeltaFreeSoundness TemplateConversionEnvironmentModel
 TemplateConversionSimulations.
From MetaRocq.UntypedSafeChecker Require OracleWhnfApplications OracleWhnfCase OracleWhnfQuot OracleWhnfConstant OracleWhnfSteps.
From Equations.Prop Require Import DepElim.
Import TemplateDeltaFreeSource.

From MetaRocq.UntypedSafeChecker Require Import OracleWhnfSoundness.

(** * A fuelled weak head evaluator with a rule hook

    docs/nat-whnf-rule.md, sections 8.1 and 9. The evaluator runs the
    reference [whnf_step] and answers its nested weak head requests by
    itself, with less fuel; it answers a comparison request by [None], so
    the singleton rule never fires. Two hooks carry the native rule: [keep]
    leaves a registered constant folded, and [rule] may replace an answer
    that is an application, either by a final answer or by a term to
    evaluate further. The evaluator is a total function; its answers are
    sound as soon as the rule is ([evaluator_sound]). *)

Variant rule_answer := rule_done (w : Ast.term) | rule_continue (w : Ast.term) | rule_none.

Definition oracle_reply (eval : Ast.Env.context -> Ast.term -> option Ast.term) (q : template_request) :
 template_response q :=
 match q return template_response q with
 | request_whnf Γ t => eval Γ t
 | request_infer _ _ => None
 | request_sort _ _ => None
 | request_compare _ _ _ _ _ => None
 | request_neutral _ _ _ => None
 end.

Fixpoint interpret (reply : forall q, template_response q) {X}
 (tree : orec template_request template_response X) : option X :=
 match tree with
 | o_ret x => Some x
 | o_grd _ _ => None
 | o_rec q k => interpret reply (k (reply q))
 end.

Definition keep_term (keep : kername -> bool) (t : Ast.term) : bool :=
 match t with Ast.tConst kn _ => keep kn | _ => false end.

(** Sharing hook of the evaluator: the identity here.  Extraction may
    replace it by a replay of completed answers (pipeline/oracle_memo.ml). *)
Definition eval_share (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (Γ : Ast.Env.context) (t : Ast.term)
  (reference : unit -> option Ast.term) : option Ast.term := reference tt.

Section Evaluator.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (keep : kername -> bool)
 (rule : (Ast.Env.context -> Ast.term -> option Ast.term) -> Ast.Env.context -> Ast.term -> rule_answer).

Fixpoint evaluator (fuel : nat) (Γ : Ast.Env.context) (t : Ast.term) : option Ast.term :=
 match fuel with
 | 0 => None
 | S fuel =>
   if keep_term keep t then Some t else
   eval_share declarations universes Γ t (fun _ =>
   match interpret (oracle_reply (evaluator fuel)) (TemplatePartial.whnf_step declarations universes Γ t) with
   | Some (Some w) =>
     match w with
     | Ast.tApp _ _ =>
       match rule (evaluator fuel) Γ w with
       | rule_done w' => Some w'
       | rule_continue t' => evaluator fuel Γ t'
       | rule_none => Some w
       end
     | _ => Some w
     end
   | _ => None
   end)
 end.
End Evaluator.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).

Definition eval_sound (eval : Ast.Env.context -> Ast.term -> option Ast.term) : Prop :=
 forall Γ t, whnf_sound (Σ := Σ) Γ t (eval Γ t) /\ whnf_stable t (eval Γ t).

(** The rule's obligation: at a typed relevant source of the answer, and with
    a sound evaluator for its own requests, what it returns is reached. *)
Definition rule_sound
 (rule : (Ast.Env.context -> Ast.term -> option Ast.term) -> Ast.Env.context -> Ast.term -> rule_answer) : Prop :=
 forall eval, eval_sound eval -> forall Γ t w, typed_relevant (Σ := Σ) Γ t -> trans t = w ->
 match rule eval (trans_local Γ) w with
 | rule_done w' | rule_continue w' => reaches (Σ := Σ) Γ t w'
 | rule_none => True
 end.

Lemma interpret_run reply X (tree : orec template_request template_response X) x :
 (forall q, oracle_answer (Σ := Σ) q (reply q)) -> interpret reply tree = Some x -> oracle_run (Σ := Σ) tree x.
Proof.
 intros sound. induction tree as [y|G k IH|q k IH]; cbn [interpret]; intro e.
 - injection e as <-. constructor.
 - discriminate e.
 - econstructor; [exact I|apply sound|apply IH; exact e].
Qed.

Lemma oracle_reply_sound eval : eval_sound eval -> forall q, oracle_answer (Σ := Σ) q (oracle_reply eval q).
Proof. intros sound [Γ t|Γ t|Γ t|Γ A s t u|Γ t u]; cbn; try exact I; [apply sound|discriminate]. Qed.

Theorem evaluator_sound keep rule : rule_sound rule ->
 forall fuel, eval_sound (evaluator declarations universes keep rule fuel).
Proof.
 intros rules fuel. induction fuel as [|fuel IH]; intros Γ' t'.
 - split; [apply whnf_sound_of_reaches; cbn; discriminate|destruct t'; cbn; try exact I; discriminate].
 - split.
   + apply whnf_sound_of_reaches. intros Γ t A s w -> -> typed sorted relevant er.
     assert (rel : typed_relevant (Σ := Σ) Γ t) by (exists A, s; repeat split; assumption).
     cbn [evaluator] in er. destruct (keep_term keep (trans t)).
     { injection er as <-. apply reaches_refl. }
     unfold eval_share in er.
     destruct (interpret _ _) as [[w1|]|] eqn:run; try discriminate er.
     apply (interpret_run _ _ _ _ (oracle_reply_sound _ IH)) in run.
     destruct (whnf_step_oracle_sound wfΣ hInj hHeads hNorm translated _ _ _ run) as [sound _].
     pose proof (whnf_sound_reaches wfΣ _ _ _ _ _ w1 sound typed sorted relevant eq_refl) as base.
     assert (plain : Some w1 = Some w -> reaches (Σ := Σ) Γ t w) by (intros [= <-]; exact base).
     destruct w1; try exact (plain er). clear plain.
     eapply (reaches_trans wfΣ); [exact rel|exact base|]. intros t1 rel1 e1.
     pose proof (rules _ IH Γ t1 _ rel1 e1) as fired.
     destruct (rule _ _ _) as [w'|t'|].
     * injection er as <-. exact fired.
     * eapply (reaches_trans wfΣ); [exact rel1|exact fired|]. intros t2 (A2 & s2 & typed2 & sorted2 & relevant2) e2.
       destruct (IH (trans_local Γ) t') as [sound' _]. subst t'.
       exact (whnf_sound_reaches wfΣ _ _ _ _ _ w sound' typed2 sorted2 relevant2 er).
     * injection er as <-. rewrite <- e1. apply reaches_refl.
   + destruct t'; try exact I; cbn; intros w e; injection e as <-; reflexivity.
Qed.

End Soundness.
