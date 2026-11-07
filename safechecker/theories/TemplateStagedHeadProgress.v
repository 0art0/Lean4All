(* Distributed under the terms of the MIT license. *)
(** The retained termination order also governs head evaluation in a staged
    environment. Comparison and head hypotheses are requested only for the
    strictly smaller tasks already selected by the ordinary proof. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine
  PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionPartialProofs
  TemplateConversionComparisonRanks.
From MetaRocq.PCUIC.Conversion Require Import PCUICFixArgumentRelevance.
From MetaRocq.SafeChecker Require Import TemplateFixpointCompleteness
  TemplateConversionTwoContexts TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReduction TemplateStagedReaders.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound
  PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionComparisonRanks.TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateMetadataCompleteness TemplateFixpointCompleteness TemplateConversionComparisonRanks.TemplateConversionRankProgress TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialCongruence TemplateConversionPartialEndpoint TemplateConversionPartialOrder TemplateConversionPartialReduction TemplateConversionPartialSimulation TemplateConversionPartialIota TemplateConversionPartialSingleton PartialFixpointGraph TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section StagedHeadProgress.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds).
Let declarations := staged_completed_view ds.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_universes Σ).
Context `{model : template_local_model declarations universes}.

Theorem staged_wrap_reducing_case Γ w ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (typed_child : typing Σ Γ c T)
  (ready : template_wrap_ready (Σ := Σ) w (tCase ci p c brs))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (tCase ci p c brs)))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun c => typing Σ Γ c T) (fun c => template_wrap w (tCase ci p c brs)) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hHeads hNorm hComparison typed step)
    (fun x y typed step => template_wrap_step Γ w _ _
      (template_wrap_ready_other w _ (tCase ci p x brs) I ready)
      (C.dn_step_case Σ Γ ci p x y brs T md id declared relevant typed step)))
    as [prefix same_length].
  intros A0 wtyped0 wrel0.
  destruct (template_wrap_typed wfΣ Γ w _ A0 wtyped0 wrel0) as [Y0 [typed_case _]].
  destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ declared
    (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed_case declared))
    as [rawmd [rawid [[block body] lookup]]].
  refine (template_partial_head_context_progress wfΣ hInj hHeads hNorm hComparison Γ c T (fun c => template_wrap w (tCase ci p c brs))
    typed_child parent inner inner_smaller prefix _ _ _ _ A0 wtyped0 wrel0).
  - now rw same_length.
  - intro equal. cbv beta. rewrite !template_wrap_trans.
    assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
    { now rw (template_translated_relevance _ _ _ _ _ _ body). }
    exact (template_generic_head_equal_case declarations universes (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (trans inner.(head_task_end))
      (map template_erased_branch brs) rawmd rawid lookup raw_relevant equal).
  - intros X typed scrutinee_relevant.
    destruct (template_wrap_typed wfΣ Γ w _ X typed scrutinee_relevant) as [Y [typed' relevant']].
    exact (template_case_scrutinee_relevant wfΣ hInj hNorm declared relevant typed' typed_child).
  - exact earlier.
Qed.


Lemma staged_wrap_primitive_step Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (ready : template_wrap_ready (Σ := Σ) w t)
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w t))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  apply template_partial_wrap_progress. intros A typed rel.
  exact (staged_contraction_prefix wfΣ ds translated universes Γ t u contraction _
    (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w t u step ready parent earlier A typed rel)).
Qed.

Lemma staged_wrap_atom_primitive_spine Γ w t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (ready : template_wrap_ready (Σ := Σ) w (mkApps t outer))
  (parent : template_head_task (Σ := Σ) Γ (template_wrap w (mkApps t outer)))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (staged_wrap_primitive_step Γ w t u step contraction ready parent earlier).
  - exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w t u step (a :: outer) atom
      ltac:(discriminate) ready parent earlier).
Qed.

Local Ltac partial_primitive_spine source_step w outer ready parent earlier :=
  lazymatch type of source_step with
  | C.certified_derivation ?env (C.nj_step ?ctx ?src ?dst) =>
      let primitive := fresh "primitive" in
      assert (primitive : template_head_contraction env ctx src dst) by (econstructor; eassumption);
      exact (staged_wrap_atom_primitive_spine ctx w src dst source_step primitive eq_refl outer ready parent earlier)
  end.

Local Ltac wrap_intro w parent :=
  apply (template_partial_wrap_progress _ w _ parent);
  let X0 := fresh "X0" in let wtyped := fresh "wtyped" in let wrel := fresh "wrel" in
  intros X0 wtyped wrel;
  let X := fresh "X" in let typed := fresh "typed" in let rel := fresh "rel" in
  destruct (template_wrap_typed wfΣ _ w _ X0 wtyped wrel) as [X [typed rel]].

Theorem staged_head_step j (cert : C.certified_derivation Σ j) :
  template_partial_step_statement j cert.
Proof.
  induction cert; cbn [template_partial_step_statement] in *; try exact tt.
  all: intros w outer parent ready bounded earlier.
  all: lazymatch type of bounded with
    | certified_derivation_size _ ?step < _ => pose (source_step := step)
    end.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    exact (template_partial_simulate_beta declarations universes Γ
      na sA sB A B na' sA' sB' A' B' b a outer _ next).
  - partial_primitive_spine source_step w outer ready parent earlier.
  - assert (selected : ∑ decl, (nth_error Γ i = Some decl) * (decl.(decl_body) = Some body)).
    { clear -e. destruct (nth_error Γ i) as [decl|] eqn:found; [|discriminate e].
      cbn in e. injection e as defined. exists decl. exact (eq_refl, defined). }
    destruct selected as [decl [found defined]]. partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (staged_typed_iota wfΣ ds translated universes (Some (trans parent.(head_task_end)))
        d e e0 e1 typed (template_iota_instance_agreement wfΣ hInj hNorm typed)
        (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel)).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
        template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
      assert (guard_lower : template_task_lt (task_types _ _ _ _ guard_task)
        (task_head Γ _ parent)).
      { left. change (csize cert1 + csize cert2 < template_head_task_size parent).
        change (S (csize cert1 + csize cert2 + csize cert3) < template_head_task_size parent) in bounded. lia. }
      replace (Some (trans parent.(head_task_end))) with
        (if constructor_fields_are_proofs d.(C.ic_cdecl) && true
         then Some (trans parent.(head_task_end)) else Some (trans (tCase ci p c brs)))
        by (rw (normal_case_guard_fields _ _ _ _ e); reflexivity).
      apply (staged_certified_singleton wfΣ ds translated universes Γ ci p c brs d true
        (trans parent.(head_task_end))).
      * pose proof (compared := earlier _ guard_lower).
        change (template_local_call (request_compare (trans_local (C.ic_context d))
          (Ast.tSort Sort.type0) (Sort.super Sort.type0)
          (trans (C.ic_left d)) (trans (C.ic_right d))) (Some (normal_form_eqb Σ nl nr))) in compared.
        now rw (normal_case_guard_comparison _ _ _ _ e) in compared.
      * intro accepted. exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - partial_primitive_spine source_step w outer ready parent earlier.
  - partial_primitive_spine source_step w outer ready parent earlier.
  - wrap_intro w parent.
    pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
      (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel).
    pose (value := trans parent.(head_task_end)).
    change (template_local_call (request_whnf (trans_local Γ)
      (trans (mkApps (mkApps fn args) outer))) (Some value)) in next.
    change (template_local_call (request_whnf (trans_local Γ)
      (trans (mkApps (mkApps (tFix mfix idx) args) outer))) (Some value)).
    rw -mkApps_app in next.
    rewrite <- mkApps_app.
    assert (typed_flat : typing Σ Γ (mkApps (tFix mfix idx) (args ++ outer)) X).
    { rw mkApps_app. exact typed. }
    assert (inside : narg < #|args|) by (apply nth_error_Some; rw e1; discriminate).
    assert (selected : nth_error (args ++ outer) narg = Some a).
    { rw nth_error_app1; assumption. }
    assert (constructor : isConstruct_app a.(aa_arg) = true).
    { pose proof e0 as selected_constructor. unfold is_constructor in selected_constructor.
      now rw nth_error_map e1 in selected_constructor. }
    exact (template_partial_constructor_fix wfΣ hInj hNorm Γ mfix idx (args ++ outer)
      X narg fn a Targ (Some value) typed_flat e selected constructor t0 i next).
  - subst narg.
    assert (flattened : mkApps (mkApps (tFix mfix idx) (pre ++ a :: suffix)) outer =
      mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))).
    { rw -mkApps_app -app_assoc. reflexivity. }
    pose (wflattened := f_equal (template_wrap w) flattened).
    assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))))
      by (rewrite -flattened; exact ready).
    pose (flat_parent := template_head_task_transport wflattened parent).
    destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback].
    apply readback.
    destruct (template_wrap_fix_argument_smaller wfΣ hInj hHeads hNorm hComparison w a e eq_refl
      (Targ; (t, i)) flat_ready flat_parent) as [inner smaller].
    exact (template_partial_wrap_reducing_fix_argument wfΣ hInj hHeads hNorm hComparison Γ w mfix idx pre a (suffix ++ outer) fn Targ
      e t i flat_ready flat_parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier).
  (** The quotient steps follow the Template step: the eliminator's matched
      node is a [Quot.mk] spine, which the Template step recognizes after
      reducing it to itself, or that node reduces first. *)
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      pose (value := trans parent.(head_task_end));
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)))) (Some value)) in next;
      rw trans_mkApps in next; cbn [map aa_arg] in next;
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]) outer))) (Some value));
      rewrite <- mkApps_app;
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5; n6] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n6 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotLift,
        targ : typing _ _ (aa_arg n6) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        refine (template_partial_constructor_quot wfΣ hInj hNorm (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ c u decl QuotLift ([n1; n2; n3; n4; n5; n6] ++ outer)
          X 5 n6 mk3 n4 Tq (Some value) d kd eq_refl typed_flat eq_refl eq_refl _ _ targ rel next);
        rw spine; [exact (template_partial_quot_mk_stop wfΣ (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ mk u' decl' [mk1; mk2; mk3'] dmk kmk)
                  |exact (template_quot_mk_spine_some (staged_constants_translated wfΣ ds translated) mk u' decl' mk1 mk2 mk3' dmk kmk)]
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotLift,
      targ : typing _ _ (aa_arg ?n6) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n6) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5; ?n6]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5; n6]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ n6 :: outer)))
        by (rewrite -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison (pre := [n1; n2; n3; n4; n5]) (suffix := outer) w n6 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument wfΣ hInj hHeads hNorm hComparison (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ w c u decl QuotLift [n1; n2; n3; n4; n5] n6 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_lift_arg Σ Γ c u decl n1 n2 n3 n4 n5 (template_replace_argument n6 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - wrap_intro w parent.
    lazymatch type of source_step with
    | C.certified_derivation _ (C.nj_step _ (mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5])
        (tApp ?na ?sA ?sB ?A ?B (aa_arg ?n4') (aa_arg ?mk3))) =>
      pose proof (next := template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _
        (template_head_step_mkApps Γ _ _ outer source_step) ready parent earlier X0 wtyped wrel);
      pose (value := trans parent.(head_task_end));
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps n4.(aa_arg) (mk_app_annot na sA sB A B mk3.(aa_arg) :: outer)))) (Some value)) in next;
      rw trans_mkApps in next; cbn [map aa_arg] in next;
      change (template_local_call (request_whnf (trans_local Γ)
        (trans (mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5]) outer))) (Some value));
      rewrite <- mkApps_app;
      assert (typed_flat : typing Σ Γ (mkApps (tConst c u) ([n1; n2; n3; n4; n5] ++ outer)) X)
        by (rw mkApps_app; exact typed);
      lazymatch goal with
      | spine : aa_arg n5 = mkApps (tConst ?mk ?u') [?mk1; ?mk2; ?mk3'],
        dmk : declared_constant _ ?mk ?decl', kmk : cst_quot ?decl' = Some QuotMk,
        d : declared_constant _ c ?decl, kd : cst_quot ?decl = Some QuotInd,
        targ : typing _ _ (aa_arg n5) ?Tq, rel : is_relevant _ _ _ ?Tq |- _ =>
        refine (template_partial_constructor_quot wfΣ hInj hNorm (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ c u decl QuotInd ([n1; n2; n3; n4; n5] ++ outer)
          X 4 n5 mk3 n4 Tq (Some value) d kd eq_refl typed_flat eq_refl eq_refl _ _ targ rel next);
        rw spine; [exact (template_partial_quot_mk_stop wfΣ (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ mk u' decl' [mk1; mk2; mk3'] dmk kmk)
                  |exact (template_quot_mk_spine_some (staged_constants_translated wfΣ ds translated) mk u' decl' mk1 mk2 mk3' dmk kmk)]
      end
    end.
  - lazymatch goal with
    | d : declared_constant _ ?c ?decl, kd : cst_quot ?decl = Some QuotInd,
      targ : typing _ _ (aa_arg ?n5) ?Tq, rel : is_relevant _ _ _ ?Tq,
      cert : C.certified_derivation _ (C.nj_step _ (aa_arg ?n5) ?q') |- context [mkApps (tConst ?c ?u) [?n1; ?n2; ?n3; ?n4; ?n5]] =>
      assert (flattened : mkApps (mkApps (tConst c u) [n1; n2; n3; n4; n5]) outer =
        mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)) by (rw -mkApps_app; reflexivity);
      pose (wflattened := f_equal (template_wrap w) flattened);
      assert (flat_ready : template_wrap_ready (Σ := Σ) w (mkApps (tConst c u) ([n1; n2; n3; n4] ++ n5 :: outer)))
        by (rewrite -flattened; exact ready);
      pose (flat_parent := template_head_task_transport wflattened parent);
      destruct (template_partial_head_transport Γ _ _ wflattened parent earlier) as [flat_earlier readback];
      apply readback;
      destruct (template_wrap_quot_argument_smaller wfΣ hInj hHeads hNorm hComparison (pre := [n1; n2; n3; n4]) (suffix := outer) w n5 d kd eq_refl
        (Tq; (targ, rel)) flat_ready flat_parent) as [inner smaller];
      exact (template_partial_wrap_reducing_quot_argument wfΣ hInj hHeads hNorm hComparison (staged_quot_complete ds translated) (staged_constants_translated wfΣ ds translated) Γ w c u decl QuotInd [n1; n2; n3; n4] n5 outer Tq
        d kd eq_refl targ rel
        (fun x y typed step => template_head_step_mkApps Γ _ _ outer
          (C.dn_quot_ind_arg Σ Γ c u decl n1 n2 n3 n4 (template_replace_argument n5 x) y Tq d kd typed rel step))
        flat_ready flat_parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier)
    end.
  - apply (IHcert w (mk_app_annot na sA sB A B a :: outer) parent ready).
    + change (S (csize cert) < template_head_task_size parent) in bounded.
      change (csize cert < template_head_task_size parent). lia.
    + exact earlier.
  - destruct outer as [|a outer].
    + destruct (template_wrap_case_scrutinee_smaller wfΣ w d e ready parent) as [inner smaller].
      exact (staged_wrap_reducing_case Γ w ci p c brs T mdecl idecl d e t ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + intros X0 wtyped wrel.
      destruct (template_wrap_typed wfΣ Γ w _ X0 wtyped wrel) as [X [typed rel]].
      destruct (annotated_projection_inversion typed)
        as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
      destruct (template_wrap_projection_scrutinee_smaller w ready parent) as [inner smaller].
      exact (template_partial_wrap_reducing_projection wfΣ hInj hHeads hNorm hComparison Γ w p u pars s c _ scrutinee ready parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* The lift steps [dn_up_refl], [dn_up_up], [dn_up_prod] are invisible to
     [trans], which erases [tUp]: Template continues with the same term. A
     lift is a type, so it is never applied. *)
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  - destruct outer as [|a outer].
    + wrap_intro w parent.
      exact (template_partial_wrap_continuation wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step ready parent earlier X0 wtyped wrel).
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
  (* A step under a lift with distinct sorts steps the lift's code: the
     code's own step certificate runs inside the lift frame. *)
  - destruct outer as [|a outer].
    + destruct w as [[s0 s0']|]; [destruct ready as [_ []]|].
      refine (IHcert (Some (s, s')) [] parent _ _ earlier).
      * split; [assumption|cbn [mkApps template_not_up]; assumption].
      * change (S (csize cert) < template_head_task_size parent) in bounded.
        change (csize cert < template_head_task_size parent). lia.
    + exact (template_partial_wrap_atom_step_spine wfΣ hInj hHeads hNorm hComparison Γ w _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) ready parent earlier).
Qed.

Lemma staged_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
 (earlier : forall child, template_task_lt child
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}) -> template_partial_head_call_progress child) :
 template_partial_head_call_progress
   (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
     head_task_stop := normal |}).
Proof.
 intros T typed rel.
 eapply (staged_certified_whnf_endpoint wfΣ hInj hNorm ds translated Γ t normal); [|exact typed|exact rel].
 intros Δ A B n m r left right lower.
 pose (guard_task := ({| type_task_left := left; type_task_right := right |} :
   template_type_task (Σ := Σ) Δ A B r)).
 apply (earlier (task_types Δ A B r guard_task)).
 left. exact lower.
Qed.

Theorem staged_head_body Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_partial_head_call_progress child) :
  template_partial_head_call_progress (task_head Γ t parent).
Proof.
  destruct parent as [w red stop]. unfold C.whred in red. depelim red.
  - exact (staged_whnf_endpoint Γ t stop earlier).
  - pose proof (step_progress := staged_head_step _ red1).
    cbn [template_partial_step_statement] in step_progress.
    apply (step_progress None [] {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stop |} I); [|exact earlier].
    change (csize red1 < S (csize red1 + csize red2) + csize stop). lia.
Qed.


(** Head evaluation is discharged by the shared accessibility hypothesis.
    The hypothesis for each child is selected in the caller's own forest. *)
Theorem staged_head_body_shared Γ t (parent : template_head_task (Σ := Σ) Γ t)
 (earlier : forall child,
   template_partial_obligation_lt (partial_evaluation child)
     (partial_evaluation (task_head Γ t parent)) -> template_partial_head_call_progress child) :
 template_partial_head_call_progress (task_head Γ t parent).
Proof.
 apply staged_head_body. intros child lower.
 exact (earlier child (template_partial_evaluation_lower child _ lower)).
Qed.


Corollary staged_head_body_terminates Γ t
 (parent : template_head_task (Σ := Σ) Γ t)
 (earlier : forall child, template_task_lt child (task_head Γ t parent) ->
   template_partial_head_call_progress child) A (typed : typing Σ Γ t A) (rel : is_relevant typing Σ Γ A) :
 template_local_run (request_whnf (trans_local Γ) (trans t))
   ↦ Some (trans parent.(head_task_end)).
Proof.
 apply template_local_graph_value.
 exact (staged_head_body Γ t parent earlier A typed rel).
Qed.

End StagedHeadProgress.

(** Specialize the generic proof to the actual staged split evaluator. The
    premise is the joint induction hypothesis on strictly smaller tasks;
    closing comparison progress remains a separate obligation. *)
Corollary staged_split_head_body_terminates {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ) ds
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
    Γ t (parent : template_head_task (Σ := Σ) Γ t)
    (earlier : forall child, template_task_lt child (task_head Γ t parent) ->
      template_partial_head_call_progress (model := staged_split_local_model ds (template_universes Σ)) child)
    A (typed : typing Σ Γ t A) (rel : is_relevant typing Σ Γ A) :
  staged_split_run ds (template_universes Σ)
    (split_local (request_whnf (trans_local Γ) (trans t))) ↦ Some (trans parent.(head_task_end)).
Proof.
  apply staged_split_graph_value.
  exact (staged_head_body wfΣ hInj hHeads hNorm hComparison ds translated
    (model := staged_split_local_model ds (template_universes Σ)) Γ t parent earlier A typed rel).
Qed.
