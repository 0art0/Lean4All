(* Distributed under the terms of the MIT license. *)
(** * Progress of dependent case comparison *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComplete PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICConversionCongruence.
Section CaseCore.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ Property1 Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_compare_origin_cases_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ)) ci p c brs p' c' brs' md id
    (shape : parent.(origin_request).(problem_left) = tCase ci p c brs)
    (right_shape : parent.(origin_request).(problem_right) = tCase ci p' c' brs')
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (sorts : compare_sort Σ Conv p.(psort) p'.(psort))
    (lengths : #|brs'| = #|brs|)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (positive : parent.(origin_request).(problem_kind) = CompareValue ->
      ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
    (own_positive : parent.(origin_request).(problem_kind) = CompareValue ->
      ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
    (neutralL : ∥ C.whne Σ parent.(origin_request).(problem_context) (tCase ci p c brs) ∥)
    (neutralOwn : ∥ C.whne Σ parent.(request_origin).(origin_context) (tCase ci p' c' brs') ∥)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_compare_origin_cases wfΣ hInj hNorm hComparison guards parent ci p c brs p' c' brs' md id
  shape right_shape declared instances sorts lengths nonproof positive own_positive neutralL neutralOwn supported later <> None.
Proof.
 unfold try_compare_origin_cases. cbn beta iota zeta.
 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (try_supported_telescope_result w g support
     (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
     tel leftArgs rightArgs local hl hr cover) as [answer|] eqn:computed;
   [destruct answer as [indices|error no]; [|discriminate]|exfalso;
    exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover (fun _ member => member) computed)]
 end.
 repeat (cbn beta iota zeta; first
 [ solve [discriminate]
 | lazymatch goal with |- context [later ?child ?lower] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (later child lower) as [answer|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | lazymatch goal with |- context [finish_origin_retained_result ?w ?inj ?norm ?comp ?parent ?np ?pos ?op ?sup ?answer] =>
     destruct (finish_origin_retained_result w inj norm comp parent np pos op sup answer) end
 | lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
     destruct (retained_value_decision q value answer) end
 | lazymatch goal with
   | |- context [try_origin_case_branches ?w ?inj ?norm ?parent ?info ?md ?id ?p ?p' ?c ?c' ?src ?src' ?inst ?sorts ?ht ?hu ?indices ?returns ?support ?next ?n ?ctors ?xs ?ys ?len ?hl ?hr ?ho ?cl ?cr] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (try_origin_case_branches w inj norm parent info md id p p' c c' src src' inst sorts ht hu indices returns support next n ctors xs ys len hl hr ho cl cr)
       as [answer|] eqn:computed;
     [destruct answer|exfalso; exact (try_origin_case_branches_total w inj norm parent info md id p p' c c' src src' inst sorts ht hu indices returns support next later_total n ctors xs ys len hl hr ho cl cr computed)] end
 | progress cbn [option_map]
 ]); discriminate.
Qed.
End CaseCore.
