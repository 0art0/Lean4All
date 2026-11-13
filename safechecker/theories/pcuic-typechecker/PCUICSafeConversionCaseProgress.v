(* Distributed under the terms of the MIT license. *)
(** * Progress of dependent case comparison *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComplete PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICConversionCongruence.
(** Analyze each result through a small opaque lemma. Destructing the
    entire dependent computation repeatedly copies its typing evidence. *)
Local Definition option_success {A} (x : option A) : Prop :=
  match x with Some _ => True | None => False end.
Local Lemma option_success_complete {A} (x : option A) : x <> None -> option_success x.
Proof. destruct x; cbn [option_success]; [intros _; exact I|intro h; apply h; reflexivity]. Qed.
Local Lemma option_success_sound {A} (x : option A) : option_success x -> x <> None.
Proof. destruct x; cbn [option_success]; [intros _; discriminate|contradiction]. Qed.
Local Lemma option_case_total {A B} (input : option A) (next : A -> option B) :
 option_success input -> (forall answer, option_success (next answer)) ->
 option_success (match input with Some answer => next answer | None => None end).
Proof. destruct input; cbn [option_success]; auto. Qed.
Local Lemma option_map_total {A B} (f : A -> B) input :
 option_success input -> option_success (option_map f input).
Proof. destruct input; cbn [option_success]; auto. Qed.
Local Lemma conversion_case_total {P A} (result : conversion_result P)
 (yes : P -> option A) (no : conversion_error -> (P -> False) -> option A) :
 (forall answer, option_success (yes answer)) -> (forall error rejected, option_success (no error rejected)) ->
 option_success (match result with ConvSuccess answer => yes answer | ConvError error rejected => no error rejected end).
Proof. destruct result; auto. Qed.
(** Retain proof and data lets with [pose] to preserve their dependent
    definitions. Substitute result lets with beta reduction only: [unfold]
    also zeta-reduces the continuation and duplicates its certificate forest.
    These syntactic changes defer conversion to the final kernel check. *)
Local Ltac retain_case_lets :=
 repeat first
 [ lazymatch goal with
   | |- option_success (let x := ?v in @?k x) =>
     let ty := type of v in
     lazymatch ty with
     | option _ =>
       let target := eval cbv beta in (k v) in
       change_no_check (option_success target)
     | conversion_result _ =>
       let target := eval cbv beta in (k v) in
       change_no_check (option_success target)
     | _ =>
       let name := fresh x in
       pose (name := v);
       let target := eval cbv beta in (k name) in
       change_no_check (option_success target)
     end
   end
 | progress cbv beta iota ].

Section CaseCore.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
(* These computations are consumed through their totality contracts below.
   Keeping them opaque prevents unification from expanding the retained
   certificate forest while checking the telescope call. *)
Local Opaque retained_case_components retained_telescope_support
  try_origin_prefix_comparator case_telescope_wf case_parameters case_right_parameters.
Lemma try_compare_origin_cases_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ)) ci p c brs p' c' brs' md id
    (shape : parent.(origin_request).(problem_left) = tCase ci p c brs)
    (right_shape : parent.(origin_request).(problem_right) = tCase ci p' c' brs')
    (declared : declared_inductive Σ ci.(ci_ind) md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
    (relevances : relevance_of_sort p.(psort) = relevance_of_sort p'.(psort))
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
    (later_total : forall child lower, later child lower <> None)
    (el_total_plain : forall st below accessible,
      el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
        st below accessible <> None) :
 try_compare_origin_cases wfΣ hInj hHeads hNorm hComparison guards parent ci p c brs p' c' brs' md id
  shape right_shape declared instances relevances lengths nonproof positive own_positive neutralL neutralOwn supported later <> None.
Proof.
 apply option_success_sound.
 cbv delta [try_compare_origin_cases]. retain_case_lets.

 lazymatch goal with
 | |- context [try_supported_telescope_result ?w ?g ?support
     (try_origin_prefix_comparator ?w0 ?p ?ownTel ?ownArgs ?ownWf ?ownTyped ?ownCover ?sup ?next)
     ?tel ?leftArgs ?rightArgs ?local ?hl ?hr ?cover] =>
   eapply (option_case_total
     (try_supported_telescope_result w g support
       (try_origin_prefix_comparator w0 p ownTel ownArgs ownWf ownTyped ownCover sup next)
       tel leftArgs rightArgs local hl hr cover));
   [apply option_success_complete; exact (try_origin_telescope_total w0 p ownTel ownArgs ownWf ownTyped ownCover sup next later_total
      tel leftArgs rightArgs local hl hr cover ltac:(telescope_sorts_aligned instances) eq_refl)
   |intros [indices|error no]; [|exact I]]
 end.
 repeat (retain_case_lets; first
 [ solve [exact I]
 | lazymatch goal with |- context [option_map ?f (later ?child ?lower)] =>
     let result := fresh "result" in
     eapply (option_case_total (option_map f (later child lower)));
     [apply option_map_total; apply option_success_complete; exact (later_total child lower)
     |intro result; destruct result] end
 | lazymatch goal with |- context [el_compare ?w ?inj ?quot ?norm ?comp ?g ?par ?sup ?next ?st ?b ?acc] =>
     let result := fresh "result" in
     eapply (option_case_total (el_compare w inj quot norm comp g par sup next st b acc));
     [apply option_success_complete; exact (el_total_plain st b acc)|intro result; destruct result] end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let answer := fresh "answer" in
     eapply (option_case_total (later child lower));
     [apply option_success_complete; exact (later_total child lower)|intro answer] end
 | lazymatch goal with |- context [finish_origin_retained_result ?w ?inj ?quot ?norm ?comp ?parent ?np ?pos ?op ?sup ?answer] =>
     let yes := fresh "success" in let err := fresh "error" in let no := fresh "rejected" in
     eapply (conversion_case_total (finish_origin_retained_result w inj quot norm comp parent np pos op sup answer));
     [intro yes|intros err no] end
 | lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
     let yes := fresh "success" in let err := fresh "error" in let no := fresh "rejected" in
     eapply (conversion_case_total (retained_value_decision q value answer));
     [intro yes|intros err no] end
 | lazymatch goal with
   | |- context [try_origin_case_branches ?w ?inj ?norm ?parent ?info ?md ?id ?p ?p' ?c ?c' ?src ?src' ?inst ?sorts ?ht ?hu ?indices ?returns ?support ?next ?n ?ctors ?xs ?ys ?len ?hl ?hr ?ho ?cl ?cr] =>
     let answer := fresh "answer" in
     eapply option_case_total;
     [apply option_success_complete; exact (try_origin_case_branches_total w inj norm parent info md id p p' c c' src src' inst sorts ht hu indices returns support next later_total n ctors xs ys len hl hr ho cl cr)
     |intro answer; destruct answer] end
 | progress cbn [option_map]
 ]); exact I.
Qed.
End CaseCore.
