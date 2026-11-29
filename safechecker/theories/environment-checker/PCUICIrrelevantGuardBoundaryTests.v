(* Distributed under the terms of the MIT license. *)
(** The guard preservation laws permit a guard accepting only irrelevant
    recursive definitions. This guard rejects every relevant definition but
    admits the typed proof cycle, in a well-formed environment, with its erased
    normalization certificate. Thus the previous relevant-loop refutation of
    the constant-true guard cannot simply be reused for this guard.

    No instance of [direct_kernel_assumptions] is constructed or refuted here.
    This is a boundary test of the guard laws, not a countermodel of the full
    kernel contract. No production guard is changed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICEquality PCUICAnnotationSkeleton.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTests.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
Module IrrelevantGuardBoundary.
Definition guard_relevances (m:mfixpoint):=map(fun d=>binder_relevance(dname d))m.
Definition irrelevant_guard {cf:checker_flags} : GuardChecker :=
 {|guard:=fun _ _ _ m=>forallb(fun r=>match r with Irrelevant=>true|Relevant=>false end)(guard_relevances m)=true; guard_obligations:=fun _ _=>[]|}.
Lemma guard_relevances_eq R S m m':eq_mfixpoint R S m m' -> guard_relevances m=guard_relevances m'.
Proof.
 intro same. induction same;[reflexivity|]. unfold guard_relevances in *;cbn in *.
 destruct r as[_[_[_[[names] _]]]]. unfold eq_binder_annot in names. now rw names IHsame.
Qed.
Lemma guard_relevances_names b m m' i:
 upto_names(tFixCoFix b m i)(tFixCoFix b m' i) -> guard_relevances m=guard_relevances m'.
Proof. destruct b;intro names;depelim names;eapply guard_relevances_eq;eassumption. Qed.
#[local] Instance irrelevant_guard_correct {cf:checker_flags} : @GuardCheckerCorrect cf irrelevant_guard.
Proof.
 constructor;constructor;cbn;intros.
 all:try assumption.
 all:try reflexivity.
 all:try solve [constructor].
 all:try match goal with same:map skeleton_def _=map skeleton_def _|-_=>
   apply(f_equal guard_relevances)in same;unfold guard_relevances in same;rw !map_map in same;
   change(guard_relevances mfix=guard_relevances out)in same;now rw -same end.
 all:try solve [rw -(guard_relevances_names Fix mfix mfix' idx X);assumption | rw -(guard_relevances_names CoFix mfix mfix' idx X);assumption].
 all:unfold guard_relevances,subst_instance_mfix,inst_mfix,rename_mfix;rw map_map;assumption.
Qed.

Import NestedSPropCycle.
#[local] Existing Instance sprop_checker_flags.
#[local] Existing Instance irrelevant_guard.
Lemma rejects_relevant_member kind Σ Γ m d
 (member:In d m)(relevant:binder_relevance(dname d)=Relevant):
 ~PCUICGuard.guard kind Σ Γ m.
Proof.
 intro accepted. change(forallb(fun r=>match r with Relevant=>false|Irrelevant=>true end)
  (guard_relevances m)=true)in accepted.
 pose proof(proj1(@forallb_forall relevance
   (fun r=>match r with Relevant=>false|Irrelevant=>true end)
   (guard_relevances m)) accepted)as each.
 assert(present:In Relevant(guard_relevances m)).
 { rw -relevant. unfold guard_relevances. exact(in_map (fun d=>binder_relevance(dname d)) m d member). }
 discriminate(each Relevant present).
Qed.
Lemma rejects_relevant kind Σ Γ d
 (relevant:binder_relevance(dname d)=Relevant):
 ~PCUICGuard.guard kind Σ Γ [d].
Proof. eapply rejects_relevant_member;[left;reflexivity|exact relevant]. Qed.
Lemma accepts_proof_loop : PCUICGuard.guard Fix cycle_env [] [loop_def].
Proof. reflexivity. Qed.
Theorem irrelevant_loop_typed : cycle_env ⨾ [] ⊢ loop_term : cycle_U.
Proof. exact(loop_typed accepts_proof_loop eq_refl). Qed.
Theorem irrelevant_loop_normalized :
 TypingCertificates.deep_normal cycle_env [] loop_term(nfProof loop_P_normal)
 cycle_U loop_P_normal sSProp.
Proof. exact(loop_normalized accepts_proof_loop eq_refl). Qed.
Theorem irrelevant_guard_boundary :
 GuardCheckerCorrect /\ ∥wf cycle_env∥ /\
 (∥cycle_env ⨾ [] ⊢ loop_term : cycle_U∥) /\
 (∥TypingCertificates.deep_normal cycle_env [] loop_term(nfProof loop_P_normal)
   cycle_U loop_P_normal sSProp∥) /\
 ~Acc(fun next source=>∥positivity_step cycle_env [] source next∥)loop_term.
Proof.
 split;[exact irrelevant_guard_correct|]. split;[exact(sq cycle_env_wf)|].
 split;[exact(sq irrelevant_loop_typed)|]. split;[exact(sq irrelevant_loop_normalized)|].
 exact(loop_inaccessible _ _).
Qed.
End IrrelevantGuardBoundary.
