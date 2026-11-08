(* Distributed under the terms of the MIT license. *)
(** Original container constructors are checked in the completed environment
    before marker abstraction. Parameter lets are eliminated by typed
    substitution, not by assuming a typing judgment for marker-containing
    fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity
 PCUICInduction PCUICLiftSubst PCUICClosed PCUICSigmaCalculus PCUICSubstitution PCUICSubslet PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICCompletion PCUICWeakeningEnvTyp.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Source.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma nested_expand_lets_typed (Δ : context) : forall Γ t T,
 typing Σ (Γ ,,, Δ) t T ->
 typing Σ (Γ ,,, smash_context [] Δ) (expand_lets Δ t) (expand_lets Δ T).
Proof.
 induction Δ using ctx_length_rev_ind; intros Γ0 t T typed.
 - now rw !expand_lets_nil.
 - rename Γ into Δ0. rename X into ih.
   destruct d as [na [b|] A s].
   + unfold expand_lets. rw !expand_lets_k_vdef smash_context_app_def.
     eapply ih; [now len|].
     rw /app_context -app_assoc in typed.
     eapply (substitution (Γ' := [vdef na s b A]) (s := [b])); [|exact typed].
     pose proof (typing_wf_local typed) as local.
     pose proof (All_local_env_app_inv local).1 as oldest.
     pose proof (All_local_env_tip oldest).2 as declaration.
     rw -{1}(subst_empty 0 b). constructor; [constructor|].
     rw !subst_empty. exact (unlift_TermTyp declaration).
   + unfold expand_lets. rw !expand_lets_k_vass smash_context_app_ass.
     rw /app_context -app_assoc in typed. rw /app_context -app_assoc.
     exact (ih Δ0 ltac:(now len) (Γ0 ,, vass na s A) t T typed).
Qed.

Lemma nested_checked_constructor_source_typed kn md body cd sorts
 (declared : declared_minductive Σ kn md)
 (bodies : md.(ind_bodies) <> [])
 (checked : on_constructor (lift_typing typing) Σ kn md 0 body body.(ind_indices) cd sorts) :
 ∑ T, typing Σ (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd) T.
Proof.
 destruct (on_ctype checked) as [_ [s [typed _]]].
 pose proof (typing_complete wfΣ declared bodies typed) as completed.
 rw checked.(cstr_eq) in completed.
 destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ completed) as [T tail].
 exists (expand_lets md.(ind_params) T).
 pose proof (nested_expand_lets_typed md.(ind_params) [] _ _ tail) as expanded.
 rw /app_context app_nil_r in expanded. exact expanded.
Qed.
End Source.

Section DeclaredSource.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Theorem nested_declared_constructor_source_typed kn md body cd c
 (declared : declared_constructor Σ (mkInd kn 0, c) md body cd) :
 ∑ T, typing (Σ.1, md.(ind_universes)) (smash_context [] md.(ind_params))
   (nested_constructor_source kn md body cd) T.
Proof.
 destruct (on_declared_constructor (wfΣ := wfΣ) declared) as [[oni onb] [s [selected checked]]].
 destruct declared as [[mind at_body] at_constructor].
 eapply (nested_checked_constructor_source_typed (Σ := (Σ.1, md.(ind_universes)))
   (wfΣ := wfΣ) kn md body cd s mind); [|exact checked].
 intro empty. pose proof at_body as present. rw empty in present. discriminate.
Qed.
Theorem nested_declared_body_sources_typed kn md body
 (declared : declared_inductive Σ (mkInd kn 0) md body) :
 All (fun cd => ∑ T,
   typing (Σ.1, md.(ind_universes)) (smash_context [] md.(ind_params))
     (nested_constructor_source kn md body cd) T) body.(ind_ctors).
Proof.
 destruct (on_declared_inductive (wfΣ := wfΣ) declared) as [formed checked].
 destruct declared as [mind at_body].
 assert (nonempty : md.(ind_bodies) <> []).
 { intro empty. pose proof at_body as present. rw empty in present. discriminate. }
 pose proof checked.(onConstructors) as constructors.
 eapply All2_All_left; [exact constructors|].
 intros cd sorts certified.
 exact (nested_checked_constructor_source_typed (Σ := (Σ.1, md.(ind_universes)))
   (wfΣ := wfΣ) kn md body cd sorts mind nonempty certified).
Qed.
Lemma nested_declared_inductive_arity kn i md body
 (declared : declared_inductive Σ (mkInd kn i) md body) :
 ind_realargs body =
   (context_assumptions md.(ind_params) + context_assumptions body.(ind_indices))%nat.
Proof.
 destruct (on_declared_inductive (wfΣ := wfΣ) declared) as [formed checked].
 unfold ind_realargs. rw (ind_arity_eq checked) !destArity_it_mkProd_or_LetIn.
 cbn [destArity]. rw smash_context_length /app_context context_assumptions_app.
 cbn. rw context_assumptions_app. cbn. lia.
Qed.
End DeclaredSource.

(** Positivity reduction reads global declarations, but not the universe
    declaration of the current checking problem. Original container parameters
    can therefore be inspected at their own abstract universes. *)
Lemma nested_positivity_step_universes {cf : checker_flags}
 (Σ : global_env) φ ψ Γ t u :
 positivity_step (Σ, φ) Γ t u -> positivity_step (Σ, ψ) Γ t u.
Proof.
 induction 1.
 - apply pos_beta.
 - apply pos_zeta.
 - eapply pos_delta; eassumption.
 - eapply pos_iota; eassumption.
 - eapply pos_cofix_proj; eassumption.
 - eapply pos_proj; eassumption.
 - eapply pos_fix; eassumption.
 - eapply pos_fix_arg; eassumption.
 - apply pos_up_app.
 - eapply pos_up_case; eassumption.
 - apply pos_up_proj.
 - eapply pos_up_fix_arg; eassumption.
 - eapply pos_step_app; eassumption.
 - eapply pos_step_case; eassumption.
 - eapply pos_step_proj; eassumption.
Qed.

Lemma nested_positivity_reduction_universes {cf : checker_flags}
 (Σ : global_env) φ ψ Γ t u :
 positivity_reduction (Σ, φ) Γ t u -> positivity_reduction (Σ, ψ) Γ t u.
Proof.
 induction 1.
 - apply pos_red_refl.
 - eapply pos_red_step; [eapply nested_positivity_step_universes; exact p|exact IHX].
Qed.
